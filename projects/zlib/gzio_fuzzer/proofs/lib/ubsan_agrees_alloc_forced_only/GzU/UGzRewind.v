(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzRewind — U4, on the UBSan image ([usegs]), ported from GzP.GzRewindP — gzrewind on gzio_fuzzer's image (c1)

    gzrewind (0x17390): only a reading handle without a fatal error: lseek(fd, start, SEEK_SET), then
    gz_reset inlined (its gz_error(Z_OK, NULL) frees the old message unless the error is Z_MEM_ERROR);
    -1 otherwise.  lseek by [GzOpenP.lseek_cspec], free by [GzCallees.free_spec]; the handle is carried
    across lseek by [GzKeep.gzf_keeps] and rebuilt by [GzKeep.gz_rel_move2].  [gzrewind_x_ok] proves
    [gzrewind_x_stmt], [GzContracts.gzrewind_stmt] with a success's shape ([rw_shape]: x.pos and seek 0, which
    gzseek64's call needs); [gzrewind_ok] proves [GzContracts.gzrewind_stmt] from it. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzCallees GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall GzLibP GzOpenKit GzOpenP GzKeep GzClearP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzHead14 GzOpenKit14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap UGzKeep UGzOpenKit UGzLibP UCallees UGzClear.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section GzRewind.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law usegs addr zri iblocks.
Hypothesis Hlseek : lseek_cspec gops cstack_of addr env frame.
Hypothesis Hfree : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_lseek : 16 + cstack_of CLseek <= stack_of FGzrewind.
Hypothesis Hstk_free : 16 + cstack_of CFree <= stack_of FGzrewind.

Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).

Ltac zfix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?k)) _) =>
      replace (Z_to_le_bytes 8 k) with (le8 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?k)) _) =>
      replace (Z_to_le_bytes 4 k) with (le4 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | _ => idtac
  end.

Ltac zs0 := zstep; zfix.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

Lemma implM_gbind : forall {A B : Type} (c : M St A) (k : A -> M St B) s Q ms,
  implM usegs c s (fun a s' ms' => implM usegs (k a) s' Q ms') ms -> implM usegs (gbind gops c k) s Q ms.
Proof using gbind_mbind.
  intros A B c k s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'.
Qed.

Lemma implM_gret : forall {A : Type} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma implM_evt : forall {A : Type} (c : M St A) s Q ms, evt usegs (fun ms' => implM usegs c s Q ms') ms ->
  implM usegs c s Q ms.
Proof using. intros A c s Q ms H. unfold implM in *. apply impl_from_evt. exact H. Qed.

Lemma rw_stk_keeps : forall c s m m1 O sp tp lo, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m m1 ->
  wmono usegs m m1 -> keeps usegs (fp_of addr O) m m1.
Proof using Hlaws client frame.
  intros c s m m1 O sp tp lo He MU WM. pose proof Hlaws as (_ & _ & Lssep & _).
  pose proof (Lssep _ _ _ _ _ _ _ He) as Hs. apply (disj_all_keeps usegs _ _ m m1 MU WM).
  unfold disj_all. refine (Forall_impl _ _ Hs). intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *.
  split; [lia| exact I].
Qed.

Lemma rw_fr_carry : forall c st st' m1 m2 (sp' : word) a cs, frame c st st' m1 m2 sp' [] ->
  rw_cells usegs m1 a cs -> bv_unsigned sp' <= a -> rw_cells usegs m2 a cs.
Proof using Hlaws client env addr ptr.
  intros c st st' m1 m2 sp' a cs Hf H Ha. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree usegs m1 m2 a cs H). intros x Hx. eapply Labove; [exact Hf| lia| exact I].
Qed.

Lemma rw_tail2_cover : forall (g' : G) K,
  In (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE) K -> incl (fp_of addr (gz_owned dblocks iblocks g')) K ->
  Forall (fun iv => exists jv, In jv K /\ fst jv <= fst iv /\ snd iv <= snd jv) (tail2_K addr dblocks iblocks g').
Proof using.
  intros g' K H1 H2. constructor.
  - exists (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE). split; [exact H1|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
  - apply Forall_forall. intros iv Hiv. exists iv. split; [apply H2; exact Hiv| lia].
Qed.

(** Keeping what a handle owns keeps its [tail2_K]; stated for a variable handle so the kernel never
    unfolds a concrete one. *)
Lemma rw_own_keeps : forall (g' : G) m m', keeps usegs (fp_of addr (owned (Some g'))) m m' ->
  keeps usegs (tail2_K addr dblocks iblocks g') m m'.
Proof using.
  intros g' m m' H. apply (ce_keeps_cover _ _ _ _ H). apply rw_tail2_cover;
    [left; reflexivity| intros iv Hiv; right; exact Hiv].
Qed.

Lemma rw_own_keeps2 : forall (g g' : G) m m', g_self g' = g_self g ->
  incl (fp_of addr (gz_owned dblocks iblocks g')) (fp_of addr (gz_owned dblocks iblocks g)) ->
  keeps usegs (fp_of addr (owned (Some g))) m m' -> keeps usegs (tail2_K addr dblocks iblocks g') m m'.
Proof using.
  intros g g' m m' Es Hinc H. apply (ce_keeps_cover _ _ _ _ H). apply rw_tail2_cover;
    [rewrite Es; left; reflexivity| intros iv Hiv; right; apply Hinc; exact Hiv].
Qed.

(** The state block's first 176 bytes lie in what the handle owns. *)
Lemma rw_own_sub : forall (g g' : G) lo sp, g_self g' = g_self g ->
  sub_fp [(addr (g_self g), addr (g_self g) + 184)] ((lo, sp) :: fp_of addr (owned (Some g'))).
Proof using.
  intros g g' lo sp Es x [_ Hx]. unfold GzContracts.owned, gz_allocs, fp_of in Hx. cbn [map outside fst snd] in Hx.
  rewrite Es in Hx. destruct Hx as [Hx _]. cbn [outside]. split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
Qed.

Local Notation res_api := (res_api usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** The epilogue at 0x17780: ra and s0 back, the frame popped, the return. *)
Lemma rw_exit : forall (R : option G * Z -> St -> mem -> word -> Prop) (r : option G * Z) (O0 : list (ptr * Z))
    (rao sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st1 : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo ->
  env c st1 m1 (owned (fst r)) (wz (bv_unsigned sp + -16)) tp lo -> frame c s st1 m m1 sp [] ->
  rw_cells usegs m1 (bv_unsigned sp + -16) [C8 s0o; C8 rao] ->
  R r st1 m1 a0 ->
  frm0 fc -> lo + 16 <= bv_unsigned sp ->
  evt usegs (gz_post usegs env frame rao sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun r => owned (fst r)) R r st1)
    (MS (mkR ra (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17a34) fc None m1 (seg_rom usegs)).
Proof using Hlaws client addr.
  intros R r O0 rao sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 s0 a0 a1 a2
         a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Henv0 Henv1 Hfr1 FR HR Hfc Hlo.
  pose proof Hlaws as (Lmi & Lstk & _ & _ & _ & _ & Lpop & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as Hst0.
  assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia). clear Hst0.
  assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply ge_sp_minus; lia).
  pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hsfr. cbn in Hsfr. change (Z.of_nat 16) with 16 in Hsfr.
  replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv1.
  apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|].
  split; [eapply (Lpop c st1 m1 _ sp _ tp lo s m O0 Kenv1 Henv0); [rewrite Hs16; lia| rewrite Hs16; exact Ksfr]|].
  split; [exact Hfr1|]. split; [apply keeps_nil| exact KR].
Qed.

(** Stores inside the head and the z_stream's public part keep what the result must keep. *)
Lemma rw_k176 : forall (g g' : G) mA mB, g_self g' = g_self g ->
  incl (fp_of addr (gz_owned dblocks iblocks g')) (fp_of addr (gz_owned dblocks iblocks g)) ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(addr (g_self g), addr (g_self g) + 184)] mA mB -> wmono usegs mA mB ->
  keeps usegs (tail2_K addr dblocks iblocks g') mA mB.
Proof using.
  intros g g' mA mB Es' Hinc Hdisj MUh WMh. apply (disj_all_keeps usegs _ _ mA mB MUh WMh). unfold disj_all, tail2_K.
  constructor.
  - cbn. rewrite Es'. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. split; [lia| exact I].
  - apply Forall_forall. intros iv Hiv. apply Hinc in Hiv.
    pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
    destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv). cbn.
    unfold GZ_STATE_SIZE in Hd. split; [lia| exact I].
Qed.

(** The handle gz_reset leaves of a reading handle [g]: [X] is g with x.have, past, eof, how, junk (-1), again and
    skip (with the ghost seek) reset and no message; then error, position and avail_in cleared. *)
Definition rw_res (X : G) : G := set_ain 0 (set_pos 0 (set_err Z_OK X)).

(** 1.4's gz_reset on a reading handle, before its gz_error ([GzOps.gz_reset]'s g3). *)
Definition rw_X (g : G) : G :=
  set_skip14 0 (set_again 0 (set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g)))))).

(** gz_reset's result when it frees the old message. *)
Definition rw_gS (g : G) : G := rw_res (set_msg None (rw_X g)).

(** pad0 after gz_reset's read stores: the outer runs kept, junk -1 and again 0 in the middle ones. *)
Definition rw_pad0 (pad0 : list byte) : list byte :=
  firstn 4 pad0 ++ le4 (wz (-1)) ++ le4 (wz 0) ++ firstn 4 (skipn 12 pad0).

(** A 4-byte run as one word cell (so a 4-byte store hits a cell of its width). *)
Lemma rw_cb4_c4 : forall m A cs k bs, nth_error cs k = Some (CB 4 bs) -> rw_cells usegs m A cs ->
  rw_cells usegs m A (list_repl cs k [C4 (le_bytes_to_word bs)]).
Proof.
  intros m A cs k bs Hk H. pose proof H as [[Hwf _] _].
  pose proof (cells_wf_nth cs k _ Hwf Hk) as L. cbn [cell_wf] in L.
  apply (rw_cells_repl m A cs k (CB 4 bs)); [exact Hk| cbn; tauto| | exact H].
  cbn [cells_bytes cbytes]. rewrite app_nil_r. apply le4_le_bytes_to_word. exact L.
Qed.

Lemma rw_firstn4 : forall (g : G) pad0, (16 <= length pad0)%nat -> firstn 4 (pad0_14 g pad0) = firstn 4 pad0.
Proof.
  intros g pad0 L.
  do 16 (destruct pad0 as [|? pad0]; [cbn in L; lia|]).
  unfold pad0_14. destruct (g_mode g =? GZ_READ); reflexivity.
Qed.

Lemma rw_run4 : forall (g : G) pad0, (16 <= length pad0)%nat ->
  firstn 4 (skipn 12 (pad0_14 g pad0)) = firstn 4 (skipn 12 pad0).
Proof.
  intros g pad0 L.
  do 16 (destruct pad0 as [|? pad0]; [cbn in L; lia|]).
  unfold pad0_14. destruct (g_mode g =? GZ_READ); reflexivity.
Qed.

Lemma uc4_cb : forall m A cs k (w : word), nth_error cs k = Some (C4 w) -> rw_cells usegs m A cs ->
  rw_cells usegs m A (list_repl cs k [CB 4 (le4 w)]).
Proof.
  intros m A cs k w Hk H. apply (rw_cells_repl m A cs k (C4 w)); [exact Hk| cbn; split; [reflexivity| exact I]| | exact H].
  cbn [cells_bytes cbytes]. apply app_nil_r.
Qed.

(** The head after gz_reset's read stores, as [gz_head] lays it for a reading result [g'] with junk -1 and again 0
    ([rw_pad0]); the word cells at 68 / 76 are those runs. *)
Lemma rw_head14 : forall m A (g g' : G) have nxt pos mode fd path size want inp outp direct how start eof past
                          level strategy rst skip seek err msg pad0 pad1,
  (16 <= length pad0)%nat -> g_mode g' = GZ_READ -> g_junk g' = -1 -> g_again g' = 0 ->
  rw_cells usegs m A
    [C4 (wz have); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz pos); C4 (wz mode); C4 (wz fd);
     C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp); C4 (wz direct); C4 (wz (-1)); C4 (wz how);
     C4 (wz 0); C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy); C4 (wz rst); CB 4 pad1;
     C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz msg)] ->
  rw_cells usegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        rst skip seek err msg (pad0_14 g' (rw_pad0 pad0)) pad1).
Proof.
  intros m A g g' have nxt pos mode fd path size want inp outp direct how start eof past level strategy rst skip seek
         err msg pad0 pad1 L Hm Hj Ha H.
  rewrite (rw_firstn4 g pad0 L), (rw_run4 g pad0 L) in H.
  apply (uc4_cb _ _ _ 12 (wz (-1))) in H; [| reflexivity]. cbn [list_repl app] in H.
  apply (uc4_cb _ _ _ 14 (wz 0)) in H; [| reflexivity]. cbn [list_repl app] in H.
  assert (LA : length (firstn 4 pad0) = 4%nat) by (rewrite length_firstn; lia).
  assert (LD : length (firstn 4 (skipn 12 pad0)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  destruct (pad0_14_4444 g' (firstn 4 pad0) (le4 (wz (-1))) (le4 (wz 0)) (firstn 4 (skipn 12 pad0)) LA eq_refl
              eq_refl LD) as (E1 & E2 & E3 & E4).
  unfold gz_head, rw_pad0. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl, Hj, Ha. exact H.
Qed.

Section RwX.
Variables (g X : G).
Hypotheses (Es : g_self X = g_self g) (Ehv : x_have (g_x X) = 0) (Enx : x_next (g_x X) = x_next (g_x g))
  (Emd : g_mode X = g_mode g) (Efd : g_fd X = g_fd g) (Ep : g_path X = g_path g) (Esz : g_size X = g_size g)
  (Ew : g_want X = g_want g) (Ein : g_in X = g_in g) (Eout : g_out X = g_out g) (Edr : g_direct X = g_direct g)
  (Ehow : g_how X = LOOK) (Est : g_start X = g_start g) (Eeof : g_eof X = 0) (Epast : g_past X = 0)
  (Elv : g_level X = g_level g) (Estr : g_strategy X = g_strategy g) (Ers : g_reset X = g_reset g)
  (Esk : g_skip X = 0) (Esk2 : g_seek X = 0) (Estrm : g_strm X = g_strm g) (Emsg : g_msg X = None)
  (Ejk : g_junk X = -1) (Eag : g_again X = 0) (Er : g_mode g = GZ_READ).

Lemma rw_ok : gz_ok g -> gz_ok (rw_res X).
Proof.
  intros Hg. pose proof Hg as Hg'. gz_ok_parts Hg'.
  unfold gz_ok, out_live, rw_res, set_ain, set_pos, set_strm, set_x in *.
  cbn [set_err g_x x_have x_next x_pos g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_start g_eof
       g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm s_ain s_nout s_aout s_src s_z g_again].
  rewrite ?Ehv, ?Enx, ?Emd, ?Efd, ?Ep, ?Esz, ?Ew, ?Ein, ?Eout, ?Edr, ?Ehow, ?Est, ?Eeof, ?Epast, ?Elv, ?Estr, ?Ers, ?Esk, ?Esk2, ?Estrm, ?Eag.
  unfold in_int, POS_MAX, Z_OK, LOOK in *. repeat split; try assumption; try reflexivity; try lia.
Qed.

Lemma rw_api : api_ok (Some g) -> api_ok (Some (rw_res X)).
Proof.
  intros Ha g' E. injection E as <-. destruct (Ha g eq_refl) as (_ & _ & Her).
  unfold src_ok, wr_api, er_api, msg_ok, rw_res, set_ain, set_pos, set_strm, set_x.
  cbn [set_err g_x x_have x_next x_pos g_mode g_fd g_size g_want g_direct g_how g_eof g_err g_msg g_strm s_ain s_src
       s_z g_junk].
  rewrite ?Ehv, ?Enx, ?Emd, ?Efd, ?Esz, ?Ew, ?Edr, ?Ehow, ?Eeof, ?Estrm, ?Emsg, ?Ejk.
  split; [intros E; lia|]. split; [intros E; exfalso; rewrite Er in E; unfold GZ_READ, GZ_WRITE in E; lia|].
  intros _. destruct (Her Er) as (_ & R2 & _ & _ & _ & R6 & R7 & R8 & _ & R10 & R11 & _ & R13 & _).
  (* 1.4 er_api (r5 + slot 15): how LOOK, direct as it was, junk -1 (slot 14), Z_OK (slot 15 vacuous) *)
  split; [left; reflexivity|]. split; [exact R2|]. split; [reflexivity|]. split; [left; reflexivity|].
  split; [intros E; lia|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [left; reflexivity|].
  split; [exact R10|]. split; [exact R11|]. split; [intros _; reflexivity|].
  cbn [set_err g_out]. rewrite ?Eout. split; [exact R13|]. split; [left; reflexivity|].
  (* (R) slot 16: gzrewind's handle keeps again 0 *)
  split; [unfold Z_OK, Z_BUF_ERROR; intros E; lia| exact Eag].
Qed.

Lemma rw_step : gz_ok g -> gz_step (Some g) (Some (rw_res X)) 0.
Proof.
  intros Hg. pose proof Hg as Hg'. gz_ok_parts Hg'. split; [intros E; discriminate E|].
  intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
  unfold rw_res, set_ain, set_pos, set_strm, set_x, gz_used.
  cbn [set_err g_x x_pos g_mode g_seek]. rewrite Emd, Esk2. split; [reflexivity|].
  unfold POS_MAX in *. destruct (g_seek g =? 0); cbn; lia.
Qed.

Lemma rw_fields : forall inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr (rw_res X) inp outp nxt (g_start g) 0 ni no 0 0 0 rst ao.
Proof.
  intros inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  unfold gz_fields, out_live, comp_live, rw_res, set_ain, set_pos, set_strm, set_x.
  cbn [set_err g_x x_have x_next x_pos g_mode g_size g_in g_out g_direct g_start g_how g_eof g_past g_reset g_seek
       g_skip g_strm s_ain s_src s_nout s_aout].
  rewrite ?Ehv, ?Enx, ?Emd, ?Esz, ?Ein, ?Eout, ?Edr, ?Est, ?Ehow, ?Eeof, ?Epast, ?Esk, ?Esk2, ?Estrm.
  split; [exact F1|]. split; [exact F2|]. split; [intros _ H; exfalso; exact (H Er eq_refl)|].
  split; [intros _; unfold LOOK; repeat split; reflexivity|].
  (* 1.4: the writing conjunct (reset, past) is refuted by the mode; skip is the model's, 0 *)
  split; [intros E; exfalso; exact (E Er)|]. split; [reflexivity|].
  split; [intros E; exfalso; exact (E eq_refl)|].
  split; [intros (_ & E & _); exfalso; rewrite Er in E; unfold GZ_READ, GZ_WRITE in E; lia|].
  intros E. exfalso. rewrite Er in E. unfold GZ_READ, GZ_WRITE in E. lia.
Qed.

End RwX.

(** A successful gzrewind leaves x.pos and the pending seek at 0 (gzseek64 calls gzrewind and needs it). *)
Definition rw_shape (r : option G * Z) : Prop :=
  snd r <> -1 -> forall g', fst r = Some g' -> x_pos (g_x g') = 0 /\ g_seek g' = 0.

(** [GzContracts.gzrewind_stmt] with [rw_shape] in the post. *)
Definition gzrewind_x_stmt : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> api_ok f ->
  gz_contract usegs gzio_pc_u stack_of dblocks iblocks env frame FGzrewind f (gzrewind gops f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0)
    (fun r s' m' a0' => res_api f 0 file r s' m' a0' /\ rw_shape r).

Lemma rw_shape_fail : forall r, snd r = -1 -> rw_shape r.
Proof using. intros r E N. exfalso. exact (N E). Qed.
Theorem gzrewind_x_ok : gzrewind_x_stmt.
Proof using Hstk_free Hstk_lseek Hcstk Hfree Hlseek Hzri Hzrd Hlaws client Halign cstack_of gbind_mbind gret_mret.
  unfold gzrewind_x_stmt, gz_contract, call_contract. intros f file Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [Hf Ha0] Hlo Hsp Hfc.
  subst a0.
  pose proof Hlaws as (Lmi & Lstk & Lssep & _ & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  assert (Hlo0 : 0 <= lo) by (destruct Hst as (? & _); lia).
  unfold gzio_pc_u, gzrewind.
  (* UBSan: the 16-byte frame is pushed first, on every path; the early exits pop it at 0x17834 (rw_exit) *)
  pose proof (Hcstk CLseek) as HcL; pose proof (Hcstk CFree) as HcF.
  assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply ge_sp_minus; lia).
  assert (Hsp16 : bv_unsigned (wz (bv_unsigned sp + -16)) mod 16 = 0)
    by (rewrite Hs16; replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia;
        rewrite Z.mod_add by lia; exact Hsp).
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU; pose proof (wmono_refl usegs m) as WM.
  destruct f as [g|].
  2: { (* NULL *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    unfold implM. apply impl_from_evt.
    carve_frame 16%nat Hst. zstep. zstep. zstep.
    lazymatch goal with Hm : mem_inv usegs ?m1, MU : munch _ ?m0 ?m1, WM : wmono usegs ?m0 ?m1 |- _ =>
      pose proof (Lpush c s m m1 (owned None) sp (wz (bv_unsigned sp + -16)) tp lo Henv ltac:(rewrite Hs16; lia)
                    ltac:(eapply munch_weaken; [|exact MU]; intros x [Hx _]; cbn [outside]; split; [exact Hx| exact I])
                    WM Hm) as Henv1;
      pose proof (Lloc c s m m1 sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia])) as Hfr1;
      clear MU WM; rename m1 into m1'
    end.
    zstep. zstep. zstep. try if_lit.
    apply evt_done. ileave. apply implM_gret.
    eapply (rw_exit _ (None, -1)); [exact Henv| exact Henv1| exact Hfr1| exact FR| | exact Hfc| lia].
    split; [| apply rw_shape_fail; reflexivity].
    split; [split; [rewrite gzw_wz; reflexivity| exact I]|]. split; [cbn; lia|].
    split; [apply gz_step_same; lia| intros g E; discriminate E]. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  unfold gz_head in Hhead. unfold zs_head, GZ_OFF_STRM in Hzs. subst file.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss; unfold GzContracts.owned, gz_allocs, fp_of in Hss;
    cbn [map] in Hss; apply Forall_cons_iff in Hss; destruct Hss as [HsA _]; cbn [fst snd] in HsA;
    unfold GZ_STATE_SIZE in HsA.
  unfold implM. apply impl_from_evt.
  carve_frame 16%nat Hst. zstep. zstep. zstep.
  lazymatch goal with Hm : mem_inv usegs ?m1, MU : munch _ ?m0 ?m1, WM : wmono usegs ?m0 ?m1 |- _ =>
    pose proof (Lpush c s m m1 (owned (Some g)) sp (wz (bv_unsigned sp + -16)) tp lo Henv ltac:(rewrite Hs16; lia)
                  ltac:(eapply munch_weaken; [|exact MU]; intros x [Hx _]; cbn [outside]; split; [exact Hx| exact I])
                  WM Hm) as Henv1;
    pose proof (Lloc c s m m1 sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia])) as Hfr1;
    pose proof (rw_stk_keeps c s m m1 (owned (Some g)) sp tp lo Henv MU WM) as Kt1;
    clear MU WM; rename m1 into m1'
  end.
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1' _ g Hf0
                (proj1 (Hapi g eq_refl)) Kt1) as Hf1.
  zstep. zstep. zstep. br K. zstep. zstep. ubr KA.
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K2.
  { (* not reading: -1 *)
    apply evt_done. ileave.
    apply implM_gbind. unfold gzrewind_st.
    replace (negb (g_mode g =? GZ_READ)) with true
      by (symmetry; apply negb_true_iff, Z.eqb_neq; unfold GZ_READ; intros E; apply K2; rewrite E; reflexivity).
    cbn [orb]. apply implM_gret. apply evt_done. cbv beta iota. apply implM_gret.
    eapply (rw_exit _ (Some g, -1)); [exact Henv| exact Henv1| exact Hfr1| exact FR| | exact Hfc| lia].
    split; [| apply rw_shape_fail; reflexivity].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf1]|]. split; [cbn; lia|].
    split; [apply gz_step_same; lia| exact Hapi]. }
  assert (Er0 : g_mode g = GZ_READ) by (apply mod64_int_eq_l in K2; [exact K2| lia| lia]).
  zstep. rewrite sx32_wz by lia. zstep. brf K3.
  2: zstep; zstep; brf K4.
  2: { (* a fatal error: -1 *)
    apply evt_done. ileave.
    apply implM_gbind. unfold gzrewind_st.
    replace (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) with true.
    2: { symmetry. apply negb_true_iff, orb_false_iff. split; apply Z.eqb_neq; intros E; [apply K3| apply K4];
         rewrite E; reflexivity. }
    rewrite orb_true_r. apply implM_gret. apply evt_done. cbv beta iota. apply implM_gret.
    eapply (rw_exit _ (Some g, -1)); [exact Henv| exact Henv1| exact Hfr1| exact FR| | exact Hfc| lia].
    split; [| apply rw_shape_fail; reflexivity].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf1]|]. split; [cbn; lia|].
    split; [apply gz_step_same; lia| exact Hapi]. }
  (* no fatal error: lseek(fd, start, SEEK_SET), the frame already pushed *)
  all: assert (Herr2 : g_err g = Z_OK \/ g_err g = Z_BUF_ERROR)
         by (first [left; apply (mod64_inj (g_err g) Z_OK); [lia| unfold Z_OK; lia| assumption]
                   | right; apply (mod64_inj (g_err g) Z_BUF_ERROR); [lia| unfold Z_BUF_ERROR; lia| assumption]]).
  all: clear K3; try clear K4.
  all: pose proof Hfields as Hfields0; destruct Hfields as (_ & _ & _ & Hf4 & _).
  all: destruct (Hf4 Er0) as (Est & Ehow & Eeof & Epast); clear Hf4; subst start.
  all: pose proof (keep_intro _ Hf0) as Kf0; clear Hf0 Hf1.
  all: zstep; rewrite sx32_wz by lia; zstep; zstep; zstep; zstep.
  all: apply evt_done; ileave.
  all: apply implM_gbind; unfold gzrewind_st.
  all: replace (negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) with false
         by (rewrite Er0; destruct Herr2 as [E|E]; rewrite E; reflexivity).
  all: cbv iota.
  all: apply implM_gbind; eapply implM_mono;
       [ eapply (Hlseek (owned (Some g)) (g_fd g) (g_start g) SEEK_SET ltac:(unfold in_int; lia)
                   ltac:(unfold SEEK_SET; lia) ltac:(lia));
         [ exact Henv1
         | split; [rewrite gzw_wz; reflexivity|]; split; [rewrite gzw_wz; reflexivity| reflexivity]
         | rewrite Hs16; lia| exact Hsp16| exact Hfc ]
       | ].
  all: intros r st2 ms2 Hpost.
  all: destruct Hpost as (y0 & y1 & y2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & F2 & fc2 & m2 &
                          Ems & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR2).
  all: subst ms2.
  all: replace (ret_pc (wz 96684)) with (wz 96684) by (apply bv_eq; vm_compute; reflexivity).
  all: zh_drop_all_tac.
  (* back from lseek: the frame, the handle's cells, the frame and keeps since the entry *)
  all: pose proof (rw_fr_carry _ _ _ _ _ _ _ _ Hfr2 FR ltac:(rewrite Hs16; lia)) as FR2; clear FR.
  all: assert (HinA : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (owned (Some g))))
         by (left; reflexivity).
  all: lazymatch type of Hhead with rw_cells _ _ ?A0 ?cs0 =>
         pose proof (rw_cells_keeps _ _ _ A0 cs0 _ _ Hkp2 HinA ltac:(lia)
                       ltac:(cbn [cells_size csize Nat.add]; unfold GZ_STATE_SIZE; lia) Hhead) as Hhead2 end.
  all: lazymatch type of Hzs with rw_cells _ _ ?A0 ?cs0 =>
         pose proof (rw_cells_keeps _ _ _ A0 cs0 _ _ Hkp2 HinA ltac:(lia)
                       ltac:(cbn [cells_size csize Nat.add]; unfold GZ_STATE_SIZE; lia) Hzs) as Hzs2 end.
  all: clear Hhead Hzs.
  all: assert (Hfr12 : frame c s st2 m m2 sp [])
         by exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ [] [] Hfr2 ltac:(rewrite Hs16; lia) (fun x H => H))).
  all: assert (Kt12 : keeps usegs (fp_of addr (owned (Some g))) m m2) by (eapply keeps_trans; [exact Kt1| exact Hkp2]).
  all: unfold keep in Kf0.
  all: pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s st2 m m2 _ g Kf0
                     (proj1 (Hapi g eq_refl)) Kt12) as Hf2.
  all: pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
  all: clear Hfr1 Hfr2 Kt1 Hkp2.
  all: cbv beta; destruct r as [o|e]; cbv iota in HR2 |- *.
  2, 4: (* lseek failed: -1, the handle unchanged *)
    subst b0; apply implM_gret; apply evt_done; cbv beta iota; apply implM_gret;
    zstep; zstep; zstep; first [if_lit | idtac];
    eapply (rw_exit _ (Some g, -1)); [exact Henv| exact Henv2| exact Hfr12| exact FR2| | exact Hfc2| lia];
    split; [| apply rw_shape_fail; reflexivity];
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf2]|]; split; [cbn; lia|];
    split; [apply gz_step_same; lia| exact Hapi].
  (* lseek gave the start back: gz_reset *)
  all: destruct HR2 as [-> Ho].
  all: pose proof Er0 as Er7; unfold GZ_READ in Er7.
  all: unfold head_cells, msg_addr in Hhead2.
  all: destruct (g_msg g) as [[p bs]|] eqn:Em; cbv iota in Hhead2.
  all: eapply (rw_cb4_c4 _ _ _ 12) in Hhead2; [| reflexivity].
  all: eapply (rw_cb4_c4 _ _ _ 14) in Hhead2; [| reflexivity].
  all: cbn [list_repl app] in Hhead2.
  2, 4: (* no message *)
    apply implM_gbind; unfold gz_reset; cbv zeta;
    replace (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ) with true by (cbn; rewrite Er0; reflexivity); cbv iota;
    apply implM_gbind; unfold gz_error;
    (match goal with |- context [g_msg ?x] => replace (g_msg x) with (g_msg g) by reflexivity end);
    rewrite Em; cbv iota;
    apply implM_gbind; apply implM_gret; apply evt_done; cbv beta zeta; cbv iota;
    apply implM_gret; apply evt_done; cbv beta;
    apply implM_gret; apply evt_done; cbv beta;
    apply implM_gret; apply evt_done; cbv beta iota;
    apply implM_gret;
    pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 184)] m2) as MU3;
    pose proof (wmono_refl usegs m2) as WM3;
    zstep; zstep; zstep; br K5;
    zstep; zstep; rewrite sx32_wz by lia; zs0; zstep; zstep; zs0; zstep; br K6;
    zstep; zs0; zs0; zs0; zstep; zs0; zs0; zstep; first [if_lit | idtac]; zstep;
    zstep; zs0; zs0; zs0;
    (lazymatch goal with Hm : mem_inv usegs ?m3, MU : munch _ ?mA ?m3, WM : wmono usegs ?mA ?m3 |- _ =>
       destruct (Lown c st2 mA m3 (owned (Some g)) (wz (bv_unsigned sp + -16)) tp lo Henv2
                   ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                         unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                         destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                   WM Hm) as [Henv3 Hfr3];
       pose proof (rw_k176 g (rw_res (rw_X g)) mA m3
                     eq_refl (fun iv H => H) Hdisj MU WM) as Kt3;
       rename m3 into m3'
     end);
    eapply (rw_exit _ (Some (rw_res (rw_X g)), 0));
      [exact Henv| exact Henv3| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr12 (Lmono _ _ _ _ _ sp _ [] [] Hfr3
                                         ltac:(rewrite Hs16; lia) (fun x H => H)))
      | exact FR2| | exact Hfc2| lia];
    split; [| intros _ g0 E; injection E as <-; split; reflexivity];
    split; [split; [rewrite gzw_wz; reflexivity|]|];
    [ split;
      [ split; [reflexivity|];
        eapply (gz_rel_move2 addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m3' g _ nxt inp outp
                  (g_start g) 0 ni no ti to 0 0 0 rst ao (rw_pad0 pad0) pad1 p1 p2 Hmem Hz Hdisj Hrng);
          [ reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
          | reflexivity| reflexivity| right; reflexivity
          | eapply keeps_trans; [| exact Kt3];
            apply (ce_keeps_cover _ _ _ _ Kt12); apply rw_tail2_cover;
            [left; reflexivity| intros iv Hiv; right; exact Hiv]
          | unfold head_cells, msg_addr;
            cbn [rw_res rw_X set_ain set_pos set_strm set_x set_err set_skip14 set_skip set_seek set_again set_junk
                 set_how set_past set_eof set_have g_msg]; rewrite Em;
            eapply (rw_head14 _ _ g); [exact L16| exact Er0| reflexivity| reflexivity| exact Hhead2]
          | exact Hzs2
          | eapply (rw_fields g (rw_X g)); first [exact Hfields0 | exact Er0 | reflexivity] ]
      | intros g0 E; injection E as <-; split;
        [apply (rw_ok g); first [exact Hgok | exact Em | exact Er0 | reflexivity]| split; [exact Hnz| exact Hhi]] ]
    | split; [cbn; lia|]; cbn [fst]; split;
      [eapply rw_step; first [reflexivity | exact Em | exact Er0 | exact Hgok]
      | apply (rw_api g); first [exact Hapi | exact Em | exact Er0 | reflexivity]] ].
  (* an old message: the stores up to it, then free(msg) *)
  all: assert (Hp : 0 < addr p /\ addr p + (zlen bs + 1) < 2 ^ 63)
         by (rewrite Forall_forall in Hrng; apply (Hrng (addr p, addr p + (zlen bs + 1)));
             exact (in_allocs_fp addr dblocks iblocks g (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))).
  all: assert (Hzb : 0 <= zlen bs) by (unfold zlen; lia).
  all: pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 184)] m2) as MU3.
  all: pose proof (wmono_refl usegs m2) as WM3.
  all: apply implM_evt.
  all: zstep; zstep; zstep; br K5.
  all: zstep; zstep; rewrite sx32_wz by lia; zs0; zstep; zstep; zs0; zstep; br K6.
  all: zstep; zs0; zs0; zs0; zstep; zs0; zs0; zstep; br K7.
  all: zstep; rewrite sx32_wz by lia; zstep; zstep; brf K8.
  1, 3: exfalso; assert (Ee : g_err g = Z_MEM_ERROR)
          by (apply (mod64_inj (g_err g) Z_MEM_ERROR); [lia| unfold Z_MEM_ERROR; lia| exact K8]);
        destruct Herr2 as [E|E]; rewrite E in Ee; unfold Z_OK, Z_BUF_ERROR, Z_MEM_ERROR in Ee; lia.
  all: zstep.
  (* at free: env and keeps for the stores so far *)
  all: assert (Hinc2 : incl (fp_of addr (gz_owned dblocks iblocks (rw_gS g))) (fp_of addr (gz_owned dblocks iblocks g)))
         by (unfold gz_owned, z_allocs, rw_gS, rw_res;
             cbn [rw_X set_ain set_pos set_strm set_x set_err set_msg set_skip14 set_skip set_seek set_again set_junk
                  set_how set_past set_eof set_have g_size g_in g_out g_path g_msg g_strm s_z];
             rewrite Em; intros iv Hiv; unfold fp_of in Hiv |- *; rewrite ?map_app in Hiv |- *;
             cbn [map app] in Hiv |- *; apply in_app_or in Hiv; apply in_or_app;
             destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right];
             destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right; right; exact Hiv]).
  all: lazymatch goal with Hm : mem_inv usegs ?m2a, MU : munch _ ?mA ?m2a, WM : wmono usegs ?mA ?m2a |- _ =>
         destruct (Lown c st2 mA m2a (owned (Some g)) (wz (bv_unsigned sp + -16)) tp lo Henv2
                     ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                           unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                           destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                     WM Hm) as [Henv2a Hfr2a];
         pose proof (rw_k176 g (rw_gS g) mA m2a eq_refl Hinc2 Hdisj MU WM) as Kt3a;
         clear MU WM; rename m2a into m2a'
       end.
  all: assert (EOg : owned (Some g) =
                     ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                      ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ (p, zlen bs + 1) :: z_allocs dblocks iblocks g)
         by (unfold GzContracts.owned, gz_allocs, gz_owned; rewrite Em; cbn [app]; f_equal; rewrite <- app_assoc;
             reflexivity).
  all: assert (EO2 : ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                      ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ z_allocs dblocks iblocks g
                     = owned (Some (rw_gS g)))
         by (transitivity ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g)
                             ++ buf_allocs (g_out g)) ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                             :: z_allocs dblocks iblocks g);
             [cbn [app]; f_equal; rewrite <- app_assoc; reflexivity| reflexivity]).
  all: rewrite EOg in Henv2a.
  all: apply evt_done.
  all: apply implM_gbind; unfold gz_reset; cbv zeta;
       replace (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ) with true by (cbn; rewrite Er0; reflexivity); cbv iota;
       apply implM_gbind; unfold gz_error;
       (match goal with |- context [g_msg ?x] => replace (g_msg x) with (g_msg g) by reflexivity end);
       rewrite Em; cbv iota;
       apply implM_gbind; apply implM_gbind;
       (match goal with |- context [negb (?e =? Z_MEM_ERROR)] =>
          replace (negb (e =? Z_MEM_ERROR)) with true by (cbn; destruct Herr2 as [E|E]; rewrite E; reflexivity) end);
       cbv iota.
  all: eapply implM_mono;
       [ eapply (Hfree ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g)
                           ++ buf_allocs (g_out g)) ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
                   (z_allocs dblocks iblocks g) p (zlen bs + 1));
         [exact Henv2a| reflexivity| rewrite Hs16; lia| exact Hsp16| exact Hfc2]
       | ].
  all: intros [] st3 ms3 Hpost.
  all: destruct Hpost as (x0 & x1 & x2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & x3 & x4 & x5 & x6 & F3 & fc3 & m3 &
                          Ems3 & Hfc3 & Henv3 & Hfr3 & Hkp3 & _).
  all: subst ms3.
  all: replace (ret_pc (wz 96796)) with (wz 96796) by (apply bv_eq; vm_compute; reflexivity).
  all: zh_drop_all_tac.
  (* back from free: the frame, the cells, env for what the result owns *)
  all: pose proof (rw_fr_carry _ _ _ _ _ _ _ _ Hfr3 FR2 ltac:(rewrite Hs16; lia)) as FR3; clear FR2.
  all: rewrite EO2 in Henv3, Hkp3.
  all: assert (HinA3 : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (owned (Some (rw_gS g)))))
         by (rewrite <- EO2; left; reflexivity).
  all: lazymatch type of Hhead2 with rw_cells _ _ ?A0 ?cs0 =>
         pose proof (rw_cells_keeps _ _ _ A0 cs0 _ _ Hkp3 HinA3 ltac:(lia)
                       ltac:(cbn [cells_size csize Nat.add]; unfold GZ_STATE_SIZE; lia) Hhead2) as Hhead3 end.
  all: lazymatch type of Hzs2 with rw_cells _ _ ?A0 ?cs0 =>
         pose proof (rw_cells_keeps _ _ _ A0 cs0 _ _ Hkp3 HinA3 ltac:(lia)
                       ltac:(cbn [cells_size csize Nat.add]; unfold GZ_STATE_SIZE; lia) Hzs2) as Hzs3 end.
  all: clear Hhead2 Hzs2.
  all: pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
  all: pose proof (rw_own_keeps (rw_gS g) _ _ Hkp3) as Kt3b.
  all: cbv beta; apply implM_gret; apply evt_done; cbv beta zeta; cbv iota;
       apply implM_gret; apply evt_done; cbv beta;
       apply implM_gret; apply evt_done; cbv beta;
       apply implM_gret; apply evt_done; cbv beta iota;
       apply implM_gret.
  all: pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 184)] m3) as MU4.
  all: pose proof (wmono_refl usegs m3) as WM4.
  all: zstep; zs0; zstep; zs0; zs0; zs0.
  all: lazymatch goal with Hm : mem_inv usegs ?m4, MU : munch _ ?mA ?m4, WM : wmono usegs ?mA ?m4 |- _ =>
         destruct (Lown c st3 mA m4 (owned (Some (rw_gS g))) (wz (bv_unsigned sp + -16)) tp lo Henv3
                     (munch_weaken _ _ _ _ (rw_own_sub g (rw_gS g) _ _ eq_refl) MU)
                     WM Hm) as [Henv4 Hfr4];
         pose proof (rw_k176 g (rw_gS g) mA m4 eq_refl Hinc2 Hdisj MU WM) as Kt3c;
         rename m4 into m4'
       end.
  all: assert (Kt : keeps usegs (tail2_K addr dblocks iblocks (rw_gS g)) m m4')
         by (eapply keeps_trans;
             [ exact (rw_own_keeps2 g (rw_gS g) _ _ eq_refl Hinc2 Kt12)
             | eapply keeps_trans; [exact Kt3a| eapply keeps_trans; [exact Kt3b| exact Kt3c]] ]).
  all: eapply (rw_exit _ (Some (rw_gS g), 0));
       [ exact Henv| exact Henv4
       | exact (Ltrans _ _ _ _ _ _ _ _ _
                  (Ltrans _ _ _ _ _ _ _ _ _
                     (Ltrans _ _ _ _ _ _ _ _ _ Hfr12
                        (Lmono _ _ _ _ _ sp _ [] [] Hfr2a ltac:(rewrite Hs16; lia) (fun x H => H)))
                     (Lmono _ _ _ _ _ sp _ [] [] Hfr3 ltac:(rewrite Hs16; lia) (fun x H => H)))
                  (Lmono _ _ _ _ _ sp _ [] [] Hfr4 ltac:(rewrite Hs16; lia) (fun x H => H)))
       | exact FR3| | exact Hfc3| lia].
  all: split; [| intros _ g0 E; injection E as <-; split; reflexivity].
  all: split; [split; [rewrite gzw_wz; reflexivity|]|];
       [ split;
         [ split; [reflexivity|];
           eapply (gz_rel_move2 addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m4' g _ nxt inp outp
                     (g_start g) 0 ni no ti to 0 0 0 rst ao (rw_pad0 pad0) pad1 p1 p2 Hmem Hz Hdisj Hrng);
             [ reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
             | reflexivity| reflexivity| left; reflexivity| exact Kt
             | unfold head_cells, msg_addr;
               cbn [rw_gS rw_res rw_X set_ain set_pos set_strm set_x set_err set_msg set_skip14 set_skip set_seek
                    set_again set_junk set_how set_past set_eof set_have g_msg];
               eapply (rw_head14 _ _ g); [exact L16| exact Er0| reflexivity| reflexivity| exact Hhead3]
             | exact Hzs3
             | eapply (rw_fields g (set_msg None (rw_X g))); first [exact Hfields0 | exact Er0 | reflexivity] ]
         | intros g0 E; injection E as <-; split;
           [apply (rw_ok g); first [exact Hgok | exact Er0 | reflexivity]| split; [exact Hnz| exact Hhi]] ]
       | split; [cbn; lia|]; cbn [fst]; split;
         [eapply rw_step; first [reflexivity | exact Er0 | exact Hgok]
         | apply (rw_api g); first [exact Hapi | exact Er0 | reflexivity]] ].
Qed.

Lemma gz_post_mono : forall {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St)
    (m : mem) (lo : Z) (X K : list (Z * Z)) (O' : A -> list (ptr * Z)) (R R' : A -> St -> mem -> word -> Prop)
    (r : A) (s' : St) (ms' : machine_state),
  (forall r s' m' a0', R r s' m' a0' -> R' r s' m' a0') ->
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms' ->
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R' r s' ms'.
Proof using.
  intros A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R R' r s' ms' HR Hp.
  destruct Hp as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 &
                  E & H1 & H2 & H3 & H4 & H5).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  apply HR. exact H5.
Qed.

Theorem gzrewind_ok :
  gzrewind_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof using Hstk_free Hstk_lseek Hcstk Hfree Hlseek Hzri Hzrd Hlaws client Halign cstack_of gbind_mbind gret_mret.
  intros f file Hroom Hapi. pose proof (gzrewind_x_ok f file Hroom Hapi) as H.
  unfold gz_contract, call_contract in *. intros.
  eapply implM_mono; [eapply H; eassumption|].
  intros r s' ms' Hp. eapply gz_post_mono; [| exact Hp]. intros r' s'' m' a0' [Hq _]. exact Hq.
Qed.

End GzRewind.
