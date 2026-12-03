(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 affab58f49c3e878d03d2a54383f3f23 *)
                                                  
(** * GzP.GzClearP — gzclearerr on gzio_fuzzer's image (c1)
(* reloc_lits: moved to the unpatched link (inv3) *)

    gzclearerr (0x1789c): for a reading or writing handle, eof and past cleared when reading, then
    gz_error(state, Z_OK, NULL) inlined: the old message freed (unless the error is Z_MEM_ERROR) and
    dropped, the error cleared.  free by [GzCallees.free_spec].  The handle is rebuilt by
    [GzKeep.gz_rel_move].  [gzclearerr_ok] proves [GzContracts.gzclearerr_stmt]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzCallees GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall GzLibP GzKeep GzOpenKit.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section GzClear.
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
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law psegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law psegs addr zri iblocks.
Hypothesis Hfree : free_spec psegs gops gzio_callee_pc cstack_of addr env frame.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_free : 16 + cstack_of CFree <= stack_of FGzclearerr.

Local Notation gzf := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).

(** A store of the zero register reaches the stepper as literal bytes; restate them as a cell's. *)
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
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM psegs c s Q ms)
  | _ => idtac
  end.

Lemma implM_gbind : forall {A B : Type} (c : M St A) (k : A -> M St B) s Q ms,
  implM psegs c s (fun a s' ms' => implM psegs (k a) s' Q ms') ms -> implM psegs (gbind gops c k) s Q ms.
Proof.
  intros A B c k s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'.
Qed.

Lemma implM_gret : forall {A : Type} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** A zeroed 8-byte cell as two zeroed 4-byte cells. *)
Lemma ce_split8z : forall m A cs k, nth_error cs k = Some (C8 (wz 0)) -> rw_cells psegs m A cs ->
  rw_cells psegs m A (list_repl cs k [C4 (wz 0); C4 (wz 0)]).
Proof.
  intros m A cs k Hk H. apply (rw_cells_repl m A cs k (C8 (wz 0))); [exact Hk| cbn; tauto| | exact H].
  apply bytes_eq_unsigned. vm_compute. reflexivity.
Qed.

(** The fields after eof and past are cleared (their cells now 0). *)
Lemma fields_eofpast : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr (set_past 0 (set_eof 0 g)) inp outp nxt start skip ni no how 0 0 rst ao.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  unfold gz_fields, out_live, comp_live in *. cbn [set_past set_eof g_size g_in g_out g_mode g_direct g_x g_start g_how
    g_eof g_past g_reset g_seek g_skip g_strm].
  split; [exact F1|]. split; [exact F2|]. split; [exact F3|].
  split; [intros E; destruct (F4 E) as (? & ? & _ & _); repeat split; assumption|].
  (* 1.4: the writing conjunct pins past too; it is 0 in both the cell and the state *)
  split; [intros E; destruct (F5 E) as [Er _]; split; [exact Er| reflexivity]|].
  split; [exact F6|]. split; [exact F7| exact F8].
Qed.

(** Stores below the stack pointer leave what the gz layer owns alone. *)
Lemma ce_stk_keeps : forall c s m m1 O sp tp lo, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m m1 ->
  wmono psegs m m1 -> keeps psegs (fp_of addr O) m m1.
Proof.
  intros c s m m1 O sp tp lo He MU WM. pose proof Hlaws as (_ & _ & Lssep & _).
  pose proof (Lssep _ _ _ _ _ _ _ He) as Hs. apply (disj_all_keeps psegs _ _ m m1 MU WM).
  unfold disj_all. refine (Forall_impl _ _ Hs). intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *.
  split; [lia| exact I].
Qed.

(** The saved registers (above the callee's stack pointer) across a call. *)
Lemma ce_fr_carry : forall c st st' m1 m2 (sp' : word) a cs, frame c st st' m1 m2 sp' [] ->
  rw_cells psegs m1 a cs -> bv_unsigned sp' <= a -> rw_cells psegs m2 a cs.
Proof.
  intros c st st' m1 m2 sp' a cs Hf H Ha. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree psegs m1 m2 a cs H). intros x Hx. eapply Labove; [exact Hf| lia| exact I].
Qed.

Lemma ce_keeps_cover : forall K K' m m', keeps psegs K m m' ->
  Forall (fun iv => exists jv, In jv K /\ fst jv <= fst iv /\ snd iv <= snd jv) K' -> keeps psegs K' m m'.
Proof. intros K K' m m' H HF. eapply keeps_sub; [exact H|]. apply not_outside_sub. exact HF. Qed.

Lemma ce_tail_cover : forall (g' : G) K,
  In (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE) K -> incl (fp_of addr (gz_owned dblocks iblocks g')) K ->
  Forall (fun iv => exists jv, In jv K /\ fst jv <= fst iv /\ snd iv <= snd jv) (tail_K addr dblocks iblocks g').
Proof.
  intros g' K H1 H2. constructor.
  - exists (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE). split; [exact H1|].
    cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
  - apply Forall_forall. intros iv Hiv. exists iv. split; [apply H2; exact Hiv| lia].
Qed.

(** gzclearerr's result relation. *)
Definition ce_R (g : G) (A : Z) : option G -> St -> mem -> word -> Prop :=
  fun r s' m' _ => gzf s' m' A r /\ gz_step (Some g) r 0 /\ api_ok r.

(** The API invariant after the error is cleared (and eof / past, when reading). *)
Lemma ce_api : forall (g g1 : G) mo, api_ok (Some g) ->
  g_x g1 = g_x g -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g -> g_size g1 = g_size g -> g_want g1 = g_want g ->
  g_out g1 = g_out g -> g_direct g1 = g_direct g -> g_how g1 = g_how g -> g_strm g1 = g_strm g ->
  g_junk g1 = g_junk g ->
  g_again g1 = g_again g ->
  (g_eof g1 = 0 \/ g_eof g1 = g_eof g) ->
  api_ok (Some (set_err Z_OK (set_msg mo g1))).
Proof.
  intros g g1 mo Ha Ex Emd Efd Esz Ew Eout Edr Ehow Estrm Ejk Eag Heof g' E. injection E as <-.
  destruct (Ha g eq_refl) as (Hsrc & Hwr & Her).
  unfold src_ok, wr_api, er_api, fresh_ok, msg_ok, out_ok, comp_live, in_off in *.
  cbn [set_err set_msg g_x g_mode g_fd g_size g_want g_out g_direct g_how g_strm g_eof g_err g_msg g_junk g_again].
  rewrite ?Ejk, ?Eag.
  rewrite ?Ex, ?Emd, ?Efd, ?Esz, ?Ew, ?Eout, ?Edr, ?Ehow, ?Estrm.
  split; [exact Hsrc|]. split.
  - intros Hm. destruct (Hwr Hm) as (F1 & F2 & F3 & _ & F5).
    split; [exact F1|]. split; [exact F2|]. split; [exact F3|].
    split; [unfold Z_OK, Z_MEM_ERROR; intros E; lia| exact F5].
  - intros Hm. destruct (Her Hm) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & _ & R13).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
    split; [destruct Heof as [-> | ->]; [left; reflexivity| exact R4]|].
    split; [exact R5|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [left; reflexivity|].
    split; [exact R10|]. split; [exact R11|]. split; [unfold Z_OK, Z_MEM_ERROR; intros E; lia|].
    destruct R13 as (R13 & R14 & _ & R16). split; [exact R13|]. split; [exact R14|].
    split; [unfold Z_OK, Z_BUF_ERROR; intros E; lia| exact R16].
Qed.

(** The result handle is sound. *)
Lemma ce_ok : forall (g g1 : G) (mo : option (ptr * list Z)),
  gz_ok g -> g_x g1 = g_x g -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g -> g_path g1 = g_path g ->
  g_size g1 = g_size g -> g_want g1 = g_want g -> g_in g1 = g_in g -> g_out g1 = g_out g ->
  g_direct g1 = g_direct g -> g_how g1 = g_how g -> g_start g1 = g_start g ->
  g_level g1 = g_level g -> g_strategy g1 = g_strategy g -> g_reset g1 = g_reset g -> g_skip g1 = g_skip g ->
  g_seek g1 = g_seek g -> g_strm g1 = g_strm g -> g_again g1 = g_again g -> in_int (g_eof g1) -> in_int (g_past g1) ->
  gz_ok (set_err Z_OK (set_msg mo g1)).
Proof.
  intros g g1 mo Hg Ex Emd Efd Ep Esz Ew Ein Eout Edr Ehow Est Elv Estr Ers Esk Esk2 Estrm Eag Heof Hpast.
  pose proof Hg as Hg'. gz_ok_parts Hg'.
  unfold gz_ok, out_live in *. cbn [set_err set_msg g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how
    g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm g_again].
  rewrite Ex, Emd, Efd, Ep, Esz, Ew, Ein, Eout, Edr, Ehow, Est, Elv, Estr, Ers, Esk, Esk2, Estrm, Eag.
  unfold in_int, Z_OK in *. repeat split; try assumption; try lia.
Qed.

(** From 0x178c0 (eof / past settled, the handle now [g1]): gz_error(state, Z_OK, NULL) inlined. *)
Lemma ce_tail : forall (g g1 : G) (m m1 : mem) (c : Cl) (s : St) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32)
    (nxt inp outp start skip ni no ti to how eof1 past1 rst ao : Z) (pad0 pad1 p1 p2 : list byte),
  env c s m (owned (Some g)) sp tp lo ->
  rw_cells psegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  api_ok (Some g) -> (g_mode g = GZ_READ \/ g_mode g = GZ_WRITE) -> gz_ok g -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  lo <= bv_unsigned sp - stack_of FGzclearerr -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  g_self g1 = g_self g -> g_x g1 = g_x g -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g -> g_path g1 = g_path g ->
  g_size g1 = g_size g -> g_want g1 = g_want g -> g_in g1 = g_in g -> g_out g1 = g_out g ->
  g_direct g1 = g_direct g -> g_how g1 = g_how g -> g_start g1 = g_start g ->
  g_level g1 = g_level g -> g_strategy g1 = g_strategy g -> g_reset g1 = g_reset g -> g_skip g1 = g_skip g ->
  g_seek g1 = g_seek g -> g_err g1 = g_err g -> g_msg g1 = g_msg g -> g_strm g1 = g_strm g ->
  g_junk g1 = g_junk g -> g_again g1 = g_again g ->
  in_int (g_eof g1) -> in_int (g_past g1) -> (g_eof g1 = 0 \/ g_eof g1 = g_eof g) ->
  env c s m1 (owned (Some g)) sp tp lo -> frame c s s m m1 sp [] ->
  munch [(addr (g_self g), addr (g_self g) + 136)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
  rw_cells psegs m1 (addr (g_self g)) (head_cells addr g1 nxt inp outp start skip how eof1 past1 rst pad0 pad1) ->
  gz_fields addr g1 inp outp nxt start skip ni no how eof1 past1 rst ao ->
  implM psegs (gbind gops (gz_error gops g1 Z_OK None) (fun g2 => gret gops (Some g2))) s
    (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] [] (fun r => owned r)
       (ce_R g (addr (g_self g))))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz 0x17a9c) fc None m1 (seg_rom psegs)).
Proof.
  intros g g1 m m1 c s lo ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc nxt inp outp start skip ni no ti to how eof1 past1 rst ao pad0 pad1 p1 p2
         Henv Hzs Hmem Hz Hdisj Hrng Hapi0 Hrw Hgok HA0 HA1 Hlo Hsp Hfc
         Es Ex Emd Efd Ep Esz Ew Ein Eout Edr Ehow Est Elv Estr Ers Esk Esk2 Eerr Emsg Estrm Ejk Eag Heof Hpast Heof0
         Henv1 Hfr1 MU WM Hmi1 Hhead Hf1.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst. assert (Hlo0 : 0 <= lo) by (destruct Hst as (? & _); lia).
  pose proof (Hcstk CFree) as HcF.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  destruct (Hapi0 g eq_refl) as (Hsrc & Hwr & Her).
  assert (Hmok : msg_ok g)
    by (destruct Hrw as [E|E]; [destruct (Her E) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm & _); exact Hm
                               | destruct (Hwr E) as (_ & _ & _ & Hm & _); exact Hm]).
  pose proof (keep_intro _ Hzs) as KHzs. clear Hzs.
  (* stores inside the head keep what the result keeps *)
  assert (Hkh : forall (g' : G) mA mB, g_self g' = g_self g ->
            incl (fp_of addr (gz_owned dblocks iblocks g')) (fp_of addr (gz_owned dblocks iblocks g)) ->
            munch [(addr (g_self g), addr (g_self g) + 136)] mA mB -> wmono psegs mA mB ->
            keeps psegs (tail_K addr dblocks iblocks g') mA mB).
  { intros g' mA mB Es' Hinc MUh WMh. apply (disj_all_keeps psegs _ _ mA mB MUh WMh). unfold disj_all, tail_K.
    constructor.
    - cbn. rewrite Es'. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
    - apply Forall_forall. intros iv Hiv. apply Hinc in Hiv.
      pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
      destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv). cbn.
      unfold GZ_STATE_SIZE in Hd. split; [lia| exact I]. }
  assert (EO : forall mo, owned (Some (set_err Z_OK (set_msg mo g1))) =
                          (g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                          ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                          :: (match mo with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
                          ++ z_allocs dblocks iblocks g).
  { intros mo. unfold owned, gz_allocs, gz_owned, z_allocs. cbn [set_err set_msg g_self g_size g_in g_out g_path g_msg g_strm].
    rewrite Es, Esz, Ein, Eout, Ep, Estrm. reflexivity. }
  unfold head_cells, gz_head, msg_addr in Hhead. rewrite Emsg in Hhead.
  unfold implM. apply impl_from_evt.
  destruct (g_msg g) as [[p bs]|] eqn:Em.
  - (* a message: freed (msg_ok: the error is not Z_MEM_ERROR), then dropped *)
    assert (Hp : 0 < addr p /\ addr p + (zlen bs + 1) < 2 ^ 63).
    { rewrite Forall_forall in Hrng. apply (Hrng (addr p, addr p + (zlen bs + 1))).
      exact (in_allocs_fp addr dblocks iblocks g (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em)). }
    pose proof (Lssep _ _ _ _ _ _ _ Henv1) as Hss. unfold GzContracts.owned, gz_allocs, fp_of in Hss.
    cbn [map] in Hss. apply Forall_cons_iff in Hss. destruct Hss as [HsA _]. cbn [fst snd] in HsA.
    unfold GZ_STATE_SIZE in HsA.
    assert (Hzb : 0 <= zlen bs) by (unfold zlen; lia).
    zstep. zstep. br K.
    zstep. rewrite sx32_wz by (rewrite Eerr; lia). zstep. zstep. brf K2.
    { exfalso. assert (Ee : g_err g1 = Z_MEM_ERROR)
        by (apply (mod64_inj (g_err g1) Z_MEM_ERROR); [rewrite Eerr; lia| unfold Z_MEM_ERROR; lia| exact K2]).
      rewrite Eerr in Ee. pose proof (Hmok Ee) as E. rewrite Em in E. discriminate E. }
    assert (Hne : g_err g1 <> Z_MEM_ERROR)
      by (intros E; apply K2; rewrite E; reflexivity).
    (* the old message, freed: free(msg) in a 16-byte frame *)
    assert (Hinc2 : incl (fp_of addr (gz_owned dblocks iblocks (set_err Z_OK (set_msg None g1))))
                         (fp_of addr (gz_owned dblocks iblocks g))).
    { unfold gz_owned, z_allocs; cbn [set_err set_msg g_size g_in g_out g_path g_msg g_strm].
      rewrite Esz, Ein, Eout, Ep, Estrm, Em; intros iv Hiv; unfold fp_of in Hiv |- *; rewrite ?map_app in Hiv |- *.
      cbn [map app] in Hiv |- *; apply in_app_or in Hiv; apply in_or_app.
      destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right].
      destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right; right; exact Hiv]. }
    pose proof (Hkh (set_err Z_OK (set_msg None g1)) m m1 ltac:(cbn; exact Es) Hinc2 MU WM) as Kt1.
    pose proof (keep_intro _ MU) as KMU. pose proof (keep_intro _ WM) as KWM. clear MU WM.
    pose proof (Lstk _ _ _ _ _ _ _ Henv1) as Hst1.
    assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply ge_sp_minus; lia).
    assert (Hsp16 : bv_unsigned (wz (bv_unsigned sp + -16)) mod 16 = 0).
    { rewrite Hs16. replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp. }
    pose proof (munch_refl [(lo, bv_unsigned sp)] m1) as MU2. pose proof (wmono_refl psegs m1) as WM2.
    carve_frame 16%nat Hst1.
    zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with Hm : mem_inv psegs ?m1', MU : munch _ m1 ?m1', WM : wmono psegs m1 ?m1' |- _ =>
      pose proof (Lpush c s m1 m1' (owned (Some g)) sp (wz (bv_unsigned sp + -16)) tp lo Henv1 ltac:(rewrite Hs16; lia)
                    ltac:(eapply munch_weaken; [|exact MU]; intros x [Hx _]; cbn [outside]; split; [exact Hx| exact I])
                    WM Hm) as Henv1';
      pose proof (Lloc c s m1 m1' sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia])) as Hfrl;
      pose proof (ce_stk_keeps c s m1 m1' (owned (Some g)) sp tp lo Henv1 MU WM) as Kt2;
      clear MU WM; rename m1' into m1''
    end.
    assert (EOg : owned (Some g) =
                  ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                   ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ (p, zlen bs + 1) :: z_allocs dblocks iblocks g).
    { unfold GzContracts.owned, gz_allocs, gz_owned. rewrite Em. cbn [app]. f_equal. rewrite <- app_assoc. reflexivity. }
    rewrite EOg in Henv1'.
    apply evt_done. ileave.
    apply implM_gbind. unfold gz_error. rewrite Emsg. cbv iota.
    apply implM_gbind. apply implM_gbind.
    replace (negb (g_err g1 =? Z_MEM_ERROR)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hne).
    cbv iota.
    eapply implM_mono.
    { eapply (Hfree ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                     ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) (z_allocs dblocks iblocks g) p (zlen bs + 1));
        [exact Henv1'| reflexivity| rewrite Hs16; lia| exact Hsp16| exact Hfc]. }
    intros [] st2 ms2 Hpost.
    destruct Hpost as (x0 & x1 & x2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & F2 & fc2 & m2 & Ems &
                       Hfc2 & Henv2 & Hfr2 & Hkp2 & _).
    subst ms2.
    replace (ret_pc (wz 96968)) with (wz 96968) by (apply bv_eq; vm_compute; reflexivity).
    zh_drop_all_tac.
    apply implM_gret. apply evt_done. cbv beta.
    apply implM_gret. apply evt_done. cbv beta. apply implM_gret.
    (* back in gzclearerr's frame; the frame popped *)
    pose proof (ce_fr_carry _ _ _ _ _ _ _ _ Hfr2 FR ltac:(rewrite Hs16; lia)) as FR2.
    pose proof (stk_of_rw_cells psegs _ _ _ FR2) as Hsfr. cbn in Hsfr. change (Z.of_nat 16) with 16 in Hsfr.
    replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hsfr by lia.
    pose proof (Lpop c st2 m2 _ sp _ tp lo s m _ Henv2 Henv ltac:(rewrite Hs16; lia) ltac:(rewrite Hs16; exact Hsfr))
      as Henv3.
    assert (Hfr12 : frame c s st2 m m2 sp []).
    { refine (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 Hfrl) _).
      exact (Lmono _ _ _ _ _ sp _ [] [] Hfr2 ltac:(rewrite Hs16; lia) (fun x H => H)). }
    assert (HinA2 : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
                       (fp_of addr (((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g)
                         ++ buf_allocs (g_out g)) ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ z_allocs dblocks iblocks g)))
      by (left; reflexivity).
    lazymatch type of Hhead with rw_cells _ _ ?A0 ?cs0 =>
      pose proof (rw_cells_keeps _ _ _ A0 cs0 _ _ Hkp2 HinA2 ltac:(lia) ltac:(cbn [cells_size csize Nat.add]; unfold GZ_STATE_SIZE; lia) Hhead) as Hhead2 end.
    clear Hhead.
    pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
    pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 136)] m2) as MU3.
    pose proof (wmono_refl psegs m2) as WM3.
    pose proof (keep_intro _ Henv2) as KHenv2. clear Henv2.
    assert (EO2 : ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                   ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ z_allocs dblocks iblocks g
                  = owned (Some (set_err Z_OK (set_msg None g1)))).
    { rewrite EO. cbn [app]. f_equal. rewrite <- app_assoc. reflexivity. }
    rewrite EO2 in Henv3, Hkp2.
    zstep. zstep. zstep. zstep.
    zs0. zs0. zstep.
    lazymatch goal with Hm : mem_inv psegs ?m3, MU : munch _ m2 ?m3, WM : wmono psegs m2 ?m3 |- _ =>
      destruct (Lown c st2 m2 m3 _ sp tp lo Henv3
                  ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                        unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd set_err set_msg g_self] in Hx;
                        destruct Hx as [Hx _]; cbn [outside]; rewrite Es in Hx;
                        split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                  WM Hm) as [Henv4 Hfr4];
      pose proof (Hkh (set_err Z_OK (set_msg None g1)) m2 m3 ltac:(cbn; exact Es) Hinc2 MU WM) as Kt4;
      rename m3 into m3'
    end.
    assert (Kt2' : keeps psegs (tail_K addr dblocks iblocks (set_err Z_OK (set_msg None g1))) m1 m1'').
    { apply (ce_keeps_cover _ _ _ _ Kt2). apply ce_tail_cover.
      - left. cbn. rewrite Es. reflexivity.
      - intros iv Hiv. unfold GzContracts.owned, gz_allocs, fp_of. cbn [map]. right. apply Hinc2. exact Hiv. }
    assert (Kt3' : keeps psegs (tail_K addr dblocks iblocks (set_err Z_OK (set_msg None g1))) m1'' m2).
    { apply (ce_keeps_cover _ _ _ _ Hkp2). apply ce_tail_cover.
      - left. reflexivity.
      - intros iv Hiv. unfold GzContracts.owned, gz_allocs, fp_of. cbn [map]. right. exact Hiv. }
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
    split; [exact Henv4|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr12 Hfr4)|]. split; [apply keeps_nil|].
    unfold ce_R. split; [|split].
    + split.
      * split; [cbn; rewrite Es; reflexivity|].
        eapply (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m3' g
                  (set_err Z_OK (set_msg None g1)) nxt inp outp start skip ni no ti to how eof1 past1
                  rst ao pad0 pad1 p1 p2 KHzs Hmem Hz Hdisj Hrng Hsrc);
          [cbn; exact Es| cbn; exact Ein| cbn; exact Eout| cbn; exact Ep| cbn; exact Estrm| cbn; exact Esz
          | cbn; exact Emd| cbn; exact Edr
          | unfold gz_live; cbn [set_err set_msg g_mode g_reset]; rewrite Emd, Ers; reflexivity| left; reflexivity
          | eapply keeps_trans; [exact Kt1| eapply keeps_trans; [exact Kt2'| eapply keeps_trans; [exact Kt3'| exact Kt4]]]
          | | exact Hf1].
        unfold head_cells, gz_head, msg_addr. cbn [set_err set_msg g_x g_mode g_fd g_path g_size g_want g_direct
          g_level g_strategy g_seek g_err g_msg].
        exact Hhead2.
      * intros g' E. injection E as <-.
        split; [exact (ce_ok g g1 None Hgok Ex Emd Efd Ep Esz Ew Ein Eout Edr Ehow Est Elv Estr Ers Esk Esk2 Estrm
                          Eag Heof Hpast)|].
        split; [exact HA0| exact HA1].
    + split; [intros E; discriminate E|]. intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
      cbn. rewrite Emd. split; [reflexivity|]. unfold gz_used. cbn. rewrite Ex, Esk, Esk2. lia.
    + exact (ce_api g g1 None Hapi0 Ex Emd Efd Esz Ew Eout Edr Ehow Estrm Ejk Eag Heof0).
  - (* no message: the error cleared *)
    zstep. zstep. if_lit. zs0. zstep.
    apply evt_done. ileave.
    apply implM_gbind. unfold gz_error. rewrite Emsg. cbv iota.
    apply implM_gbind. apply implM_gret. apply evt_done. cbv beta zeta.
    cbv iota.
    apply implM_gret. apply evt_done. apply implM_gret. apply evt_done.
    replace (set_err Z_OK g1) with (set_err Z_OK (set_msg None g1))
      by (destruct g1; cbn in Emsg |- *; rewrite Emsg; reflexivity).
    lazymatch goal with Hm : mem_inv psegs ?m2, MU : munch _ m ?m2, WM : wmono psegs m ?m2 |- _ =>
      destruct (Lown c s m m2 (owned (Some g)) sp tp lo Henv
                  ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                        unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                        destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                  WM Hm) as [Henv2 Hfr2];
      pose proof (Hkh (set_err Z_OK (set_msg None g1)) m m2 ltac:(cbn; exact Es) ltac:(unfold gz_owned, z_allocs; cbn [set_err set_msg g_size g_in g_out g_path g_msg g_strm]; rewrite Esz, Ein, Eout, Ep, Estrm, Em; apply incl_refl) MU WM) as Hk2;
      rename m2 into m2'
    end.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split.
    { rewrite EO. unfold GzContracts.owned, gz_allocs, gz_owned in Henv2. rewrite Em in Henv2. exact Henv2. }
    split; [exact Hfr2|]. split; [apply keeps_nil|].
    unfold ce_R. split; [|split].
    + split.
      * split; [cbn; rewrite Es; reflexivity|].
        eapply (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m2' g (set_err Z_OK (set_msg None g1)) nxt inp outp start skip ni no ti to how eof1 past1
                  rst ao pad0 pad1 p1 p2 KHzs Hmem Hz Hdisj Hrng Hsrc);
          [cbn; exact Es| cbn; exact Ein| cbn; exact Eout| cbn; exact Ep| cbn; exact Estrm| cbn; exact Esz
          | cbn; exact Emd| cbn; exact Edr
          | unfold gz_live; cbn [set_err set_msg g_mode g_reset]; rewrite Emd, Ers; reflexivity| left; reflexivity
          | exact Hk2| | exact Hf1].
        unfold head_cells, gz_head, msg_addr. cbn [set_err set_msg g_x g_mode g_fd g_path g_size g_want g_direct
          g_level g_strategy g_seek g_err g_msg].
        exact Hhead.
      * intros g' E. injection E as <-.
        split; [exact (ce_ok g g1 None Hgok Ex Emd Efd Ep Esz Ew Ein Eout Edr Ehow Est Elv Estr Ers Esk Esk2 Estrm
                          Eag Heof Hpast)|].
        split; [exact HA0| exact HA1].
    + split; [intros E; discriminate E|]. intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
      cbn. rewrite Emd. split; [reflexivity|]. unfold gz_used. cbn. rewrite Ex, Esk, Esk2. lia.
    + exact (ce_api g g1 None Hapi0 Ex Emd Efd Esz Ew Eout Edr Ehow Estrm Ejk Eag Heof0).
Qed.

Theorem gzclearerr_ok :
  gzclearerr_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof.
  unfold gzclearerr_stmt, gz_contract, call_contract. intros f file Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [Hf Ha0] Hlo Hsp Hfc.
  subst a0.
  pose proof Hlaws as (Lmi & Lstk & Lssep & _ & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  assert (Hlo0 : 0 <= lo) by (destruct Hst as (? & _); lia).
  unfold gzio_pc, gzclearerr.
  destruct f as [g|].
  2: { (* NULL *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file. rewrite gret_mret. apply implM_ret.
    zstep. if_lit. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [split; [reflexivity| intros g E; discriminate E]|].
    split; [apply gz_step_same; lia|]. intros g E; discriminate E. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. subst file.
  pose proof (keep_intro _ Hzs) as KHzs. clear Hzs.
  pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold implM. apply impl_from_evt.
  zstep. br K.
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K2.
  2: zstep; zstep; zstep; brf K3.
  2: { (* neither reading nor writing: unchanged *)
    zstep. apply evt_done. ileave. unfold not_rw.
    replace (g_mode g =? GZ_READ) with false
      by (symmetry; apply Z.eqb_neq; unfold GZ_READ; intros E; apply K3; rewrite E; reflexivity).
    replace (g_mode g =? GZ_WRITE) with false
      by (symmetry; apply Z.eqb_neq; unfold GZ_WRITE; intros E; apply K2; rewrite E; reflexivity).
    cbv iota. apply implM_gret.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [exact Hf0|]. split; [apply gz_step_same; lia|]. exact Hapi. }
  - (* writing: straight to gz_error's part *)
    assert (Ew0 : g_mode g = GZ_WRITE) by (apply mod64_int_eq_l in K2; [exact K2| lia| lia]).
    apply evt_done. ileave.
    replace (not_rw g) with false by (unfold not_rw; rewrite Ew0; reflexivity). cbv iota zeta.
    replace (g_mode g =? GZ_READ) with false by (rewrite Ew0; reflexivity). cbv iota.
    eapply (ce_tail g g m m c s lo);
      [exact Henv| exact KHzs| exact Hmem| exact Hz| exact Hdisj| exact Hrng| exact Hapi| right; exact Ew0| exact Hgok
      | exact Hnz| exact Hhi| exact Hlo| exact Hsp| exact Hfc
      | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
      | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
      | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
      | exact Heof| exact Hpast| right; reflexivity| exact Henv| apply Lrefl| exact MU| exact WM| exact Hmi| exact Hhead| exact Hfields].
  - (* reading: eof and past cleared first *)
    assert (Er0 : g_mode g = GZ_READ) by (apply mod64_int_eq_l in K3; [exact K3| lia| lia]).
    apply (rw_cells_merge_at _ _ _ 16 2) in Hhead. cbn [list_merge firstn skipn app cells_size csize Nat.add] in Hhead.
    zs0.
    apply (ce_split8z _ _ _ 16) in Hhead; try reflexivity. cbn [list_repl app] in Hhead.
    lazymatch goal with Hm : mem_inv psegs ?m1, MU : munch _ m ?m1, WM : wmono psegs m ?m1 |- _ =>
      destruct (Lown c s m m1 (owned (Some g)) sp tp lo Henv
                  ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                        unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                        destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                  WM Hm) as [Henv1 Hfr1];
      apply evt_done; ileave;
      replace (not_rw g) with false by (unfold not_rw; rewrite Er0; reflexivity); cbv iota zeta;
      replace (g_mode g =? GZ_READ) with true by (rewrite Er0; reflexivity); cbv iota;
      eapply (ce_tail g (set_past 0 (set_eof 0 g)) m m1 c s lo);
        [exact Henv| exact KHzs| exact Hmem| exact Hz| exact Hdisj| exact Hrng| exact Hapi| left; exact Er0| exact Hgok
        | exact Hnz| exact Hhi| exact Hlo| exact Hsp| exact Hfc
        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | cbn; unfold in_int; lia| cbn; unfold in_int; lia| left; reflexivity| exact Henv1| exact Hfr1| exact MU| exact WM| exact Hm
        | exact Hhead| exact (fields_eofpast g inp outp nxt start skip ni no how eof past rst ao Hfields)]
    end.
Qed.

End GzClear.
