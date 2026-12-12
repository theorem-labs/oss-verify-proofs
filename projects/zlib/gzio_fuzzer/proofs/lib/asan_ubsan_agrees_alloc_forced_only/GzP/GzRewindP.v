(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 10c37182a83f1d5fa0a4a1cae21b8a43 *)
                                                  

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzCallees GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall GzLibP GzOpenKit GzOpenP GzKeep GzClearP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzHead14 GzOpenKit14.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzRewindP () := KReplay.lz_vm "#$8#C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2Gz;GzContracts5gz_okI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01!u+r6GzDefs6x_have!t'y3g_x!ug>t!sB<3pow!v+@2!sD=8positive!sKI3!sKG!wC}nex!u}>mul!tHzg_size!tH=opp!|5~7POS_MAX!uSy5x_pos!u5~6in_int!wa|mod!}Hz4g_fd!u-|wa!v3{8g_direc!t,z5g_how!t&y7g_star!u0}eof!x@|past!v5|leve!#56y:g_strategy!u5|rese!~b}skip!#?-72eq00I!#;c>0!tc}ee!#@k29Datatypes4bool!#@p=3eqb!{k}rr!t&zs_ain!vp}trm!t'zs_nou!z_{s_aoutC!#Fg7no!#3:zGZ_READ!t+y4zle!xW{b_data!u-zg_!z_t5GzRel8out_li!#J=z5g_out!#3V+5Lists7ListDef6Forall00C!#3w:3snd!#4<<list!#5a}path!#9Q{againC:!t+m3GzP9GzRewindP8!s0'6rw_res!}}88eq_ind_!#6Vy4Z_OK!#;#8or!#;#-!xF3prod00I!zPzzbuf!yL{4LOOK!u/y6gzstrm00K!#Vy;1!xT,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#P^<;le_preorderK!#@d:1!xc<:comparison!uY4!sL92!tY<>pow_pos_nonneg!zA84True!#@Y=:pow!sf&!sJ<7!t\%eK!#4P@1I4!sg&9micromega:ZM!s1';!s|%!y?$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKi!#7>>uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!sj<6opti!{k$!sl<B!sl&C!z<@CZ!sT$Checker_sound!u0=bool01!sxA=!sx0C!zp<4find!{U@3!sD@!x<F5!sIE6!sIE7!#c-=N02!yHI5!sMI1!#3RA!t<7!#3R:!thE5Psatz!uz8!sO8!{:=3nat!sEC1!t5K4!wZ>3Pol!vD/!#R{53!vBN!}<G7!#9775False00K!#Ihyzst!#hc{g_sel!#\Ay7set_err!v6y3gzx!v5~junk!#Lx{msgK!#DI~!v6{5s_src!t&y3s_z!t$r!#l5/api_ok!#<5C1I!}|~!#LX<!tM'0!#N]77f_equal!}^~po!#P$86!#P$$!w`~6src_ok!t0~6wr_api!t0~6e!t0$!#fB9x!#Qyz6gz_src!#9qz!t,'!#3Ty8GZ_WRITE!w_~8fresh_ok!#hx<ad!#u{zin_of!#<Ky;Z_MEM_ERROR!{?~6out!}Su!#5k&GZIP!t%y<Z_DATA!v>x!wH,BUF!t0%!#9'{_z!#E-}_z01!t'~03!#9H79False!#9K~cts6msg!#>,4!#bR+1".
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
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law psegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law psegs addr zri iblocks.
Hypothesis Hlseek : lseek_cspec gops cstack_of addr env frame.
Hypothesis Hfree : free_spec psegs gops gzio_callee_pc cstack_of addr env frame.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_lseek : 16 + cstack_of CLseek <= stack_of FGzrewind.
Hypothesis Hstk_free : 16 + cstack_of CFree <= stack_of FGzrewind.

Local Notation gzf := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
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

Lemma implM_evt : forall {A : Type} (c : M St A) s Q ms, evt psegs (fun ms' => implM psegs c s Q ms') ms ->
  implM psegs c s Q ms.
Proof. intros A c s Q ms H. unfold implM in *. apply impl_from_evt. exact H. Qed.

Lemma rw_stk_keeps : forall c s m m1 O sp tp lo, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m m1 ->
  wmono psegs m m1 -> keeps psegs (fp_of addr O) m m1.
Proof.
  intros c s m m1 O sp tp lo He MU WM. pose proof Hlaws as (_ & _ & Lssep & _).
  pose proof (Lssep _ _ _ _ _ _ _ He) as Hs. apply (disj_all_keeps psegs _ _ m m1 MU WM).
  unfold disj_all. refine (Forall_impl _ _ Hs). intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *.
  split; [lia| exact I].
Qed.

Lemma rw_fr_carry : forall c st st' m1 m2 (sp' : word) a cs, frame c st st' m1 m2 sp' [] ->
  rw_cells psegs m1 a cs -> bv_unsigned sp' <= a -> rw_cells psegs m2 a cs.
Proof.
  intros c st st' m1 m2 sp' a cs Hf H Ha. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree psegs m1 m2 a cs H). intros x Hx. eapply Labove; [exact Hf| lia| exact I].
Qed.

Lemma rw_tail2_cover : forall (g' : G) K,
  In (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE) K -> incl (fp_of addr (gz_owned dblocks iblocks g')) K ->
  Forall (fun iv => exists jv, In jv K /\ fst jv <= fst iv /\ snd iv <= snd jv) (tail2_K addr dblocks iblocks g').
Proof.
  intros g' K H1 H2. constructor.
  - exists (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE). split; [exact H1|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
  - apply Forall_forall. intros iv Hiv. exists iv. split; [apply H2; exact Hiv| lia].
Qed.

(** Keeping what a handle owns keeps its [tail2_K]; stated for a variable handle so the kernel never
    unfolds a concrete one. *)
Lemma rw_own_keeps : forall (g' : G) m m', keeps psegs (fp_of addr (owned (Some g'))) m m' ->
  keeps psegs (tail2_K addr dblocks iblocks g') m m'.
Proof.
  intros g' m m' H. apply (ce_keeps_cover _ _ _ _ H). apply rw_tail2_cover;
    [left; reflexivity| intros iv Hiv; right; exact Hiv].
Qed.

Lemma rw_own_keeps2 : forall (g g' : G) m m', g_self g' = g_self g ->
  incl (fp_of addr (gz_owned dblocks iblocks g')) (fp_of addr (gz_owned dblocks iblocks g)) ->
  keeps psegs (fp_of addr (owned (Some g))) m m' -> keeps psegs (tail2_K addr dblocks iblocks g') m m'.
Proof.
  intros g g' m m' Es Hinc H. apply (ce_keeps_cover _ _ _ _ H). apply rw_tail2_cover;
    [rewrite Es; left; reflexivity| intros iv Hiv; right; apply Hinc; exact Hiv].
Qed.

(** The state block's first 184 bytes (1.4: the 136-byte head and the z_stream's public part) lie in what the
    handle owns. *)
Lemma rw_own_sub : forall (g g' : G) lo sp, g_self g' = g_self g ->
  sub_fp [(addr (g_self g), addr (g_self g) + 184)] ((lo, sp) :: fp_of addr (owned (Some g'))).
Proof.
  intros g g' lo sp Es x [_ Hx]. unfold GzContracts.owned, gz_allocs, fp_of in Hx. cbn [map outside fst snd] in Hx.
  rewrite Es in Hx. destruct Hx as [Hx _]. cbn [outside]. split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
Qed.

Local Notation res_api := (res_api psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** The epilogue at 0x17450: ra and s0 back, the frame popped, the return. *)
Lemma rw_exit : forall (R : option G * Z -> St -> mem -> word -> Prop) (r : option G * Z) (O0 : list (ptr * Z))
    (rao sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st1 : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo ->
  env c st1 m1 (owned (fst r)) (wz (bv_unsigned sp + -16)) tp lo -> frame c s st1 m m1 sp [] ->
  rw_cells psegs m1 (bv_unsigned sp + -16) [C8 s0o; C8 rao] ->
  R r st1 m1 a0 ->
  frm0 fc -> lo + 16 <= bv_unsigned sp ->
  evt psegs (gz_post psegs env frame rao sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun r => owned (fst r)) R r st1)
    (MS (mkR ra (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x1765c) fc None m1 (seg_rom psegs)).
Proof.
  intros R r O0 rao sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 s0 a0 a1 a2
         a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Henv0 Henv1 Hfr1 FR HR Hfc Hlo.
  pose proof Hlaws as (Lmi & Lstk & _ & _ & _ & _ & Lpop & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as Hst0.
  assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia). clear Hst0.
  assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply ge_sp_minus; lia).
  pose proof (stk_of_rw_cells psegs _ _ _ FR) as Hsfr. cbn in Hsfr. change (Z.of_nat 16) with 16 in Hsfr.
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
  munch [(addr (g_self g), addr (g_self g) + 184)] mA mB -> wmono psegs mA mB ->
  keeps psegs (tail2_K addr dblocks iblocks g') mA mB.
Proof.
  intros g g' mA mB Es' Hinc Hdisj MUh WMh. apply (disj_all_keeps psegs _ _ mA mB MUh WMh). unfold disj_all, tail2_K.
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
Lemma rw_cb4_c4 : forall m A cs k bs, nth_error cs k = Some (CB 4 bs) -> rw_cells psegs m A cs ->
  rw_cells psegs m A (list_repl cs k [C4 (le_bytes_to_word bs)]).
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

(** The head after gz_reset's read stores, as [gz_head] lays it for a reading result [g'] with junk -1 and again 0
    ([rw_pad0]); the word cells at 68 / 76 are those runs. *)
Lemma rw_head14 : forall m A (g g' : G) have nxt pos mode fd path size want inp outp direct how start eof past
                          level strategy rst skip seek err msg pad0 pad1,
  (16 <= length pad0)%nat -> g_mode g' = GZ_READ -> g_junk g' = -1 -> g_again g' = 0 ->
  rw_cells psegs m A
    [C4 (wz have); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz pos); C4 (wz mode); C4 (wz fd);
     C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp); C4 (wz direct); C4 (wz (-1)); C4 (wz how);
     C4 (wz 0); C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy); C4 (wz rst); CB 4 pad1;
     C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz msg)] ->
  rw_cells psegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        rst skip seek err msg (pad0_14 g' (rw_pad0 pad0)) pad1).
Proof.
  intros m A g g' have nxt pos mode fd path size want inp outp direct how start eof past level strategy rst skip seek
         err msg pad0 pad1 L Hm Hj Ha H.
  rewrite (rw_firstn4 g pad0 L), (rw_run4 g pad0 L) in H.
  apply (go_c4_cb _ _ _ 12 (wz (-1))) in H; [| reflexivity]. cbn [list_repl app] in H.
  apply (go_c4_cb _ _ _ 14 (wz 0)) in H; [| reflexivity]. cbn [list_repl app] in H.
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
  ltac2:(KReplay.run1z (kr_t_GzRewindP ()) [] "#&Tfp%1p%2p%3p%4p%5p%6p%7p'2g0000S10p,3ptrp,2DSp,2ISp,1gO4S11f0Q!s'&g001QS12Q12g001lS13g002HS14g002fS15g004CS16!st;7O1S18O2g005]S19Q18g0069S1:g006VS1;g0074S1<g007YS1=O1O1S1>Q!s@$8>S1?Q!s%,!sD$!sH%@O1S1AO2S1BO2O2S1CQ!ty$Q13Q!to$8cS1DQ!tQ%EO2S1F!sA$Eg00:@S1GQ1>g00:]S1H!u5;IO2S1JO2S1KO2S1L!t0+g00<:S1Mg00<WS1NO1g00>:S1O!t?&PO!tW%PQ1N!tm%Q!ve%?VS1Rg00A8S1S!tF;TO1S1U!t9$Rg00BUS1V!sR;WO1S1X!ur/Q!u-%YQ19Q1IQ1BO2S1ZO2S1[!sM-;Q1<!s%'!w;&\O1S1]O1S1^g00D0S1_!tD;`O2S1a!so$`!sr1!s%5?Q!ws%b!x''!s$/S1cO2S1dO2S1e!uh+EMS1f!tJ;gO1S1h!sR+FlS1i!sR;jO1S1k!y02HHS1l!sX;mO2S1n!vZ$mQ1:Q!zI$Q1bO1S1oO2S1pO2S1qO2S1r!tR+IfS1s!sx;tO1S1u!sR+KBS1v!sR;wO1S1x!sR+L_S1y!sR;zO1S1{!sR+N=S1|!sR;}O1S1~!sR+O^S2!~a;21O1S22!vR2Q<S23!sX;4O2Q19Q24Q1p!{T$25!{T%RYS26g00S3S27g00SQS28!sl9g00TnS29Q!sO$UNS2:!sw$!t&$4!wJ$=O1n010!s#$20000O3S2;!uK+UkS2<!tq;=O1S2>!uK2WGS2?!sR,g00XcS2@!sj;AO3S2B!ub&B!y3-!{N%]O1S2CO1S2DO1S2EO2S2F!v,%G!tG2Z@S2H!t/,Q!t%%IO2S2JQ13Q2IQ1JO2S2KO2S2!#3~'!sg,[]S2M!sg4NO2S2O!tm$NQ2FO2S2PO2S2Qg00]:S2RQ26Q27Q1Tg00]SS2SO3S2TO1S2U!tE$N!tE&VpB1000S2WO2S2XQ12Q!sc,IQ14O3O1S2Y!s9%g00_1S2Z!s1%`LS2[!va%g00aiS2\!vo;]O2O2Q1GQ!xe$Q2:Q1TQ2SO2S2^!x`'Q1>!xc1S2_!#58$2`O3!tv'a!z-%cD!t99!u1&!tq$Q!tl-dbS2b!tl;c!tl2^!x]'!zF4S2d!ta&eO3S2f!td'g!td%f>S2h!si$7!x2$9Q14f0!y^$f0!#6</2D!#5p'2O2i201cpB0120S2ig00f_S2j!u3+g<S2kQ27O1g00g\S2!#5&:2mO3S2nO3S2o!tO&!v$&nO2Q!zg%p!|R%i9S2q!sm;rO1S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<Q!#@C4g00jWp,1XO1O4S3=f0Q1CQ3<!u[$LQ3;Q!s:%!s1$12Q1QQ3:!s:&!s1$12Q1UQ39!s:&!s1$12Q1XQ38!s:&!s1$12Q1[Q37!s:&!s1$12Q1eQ36!s:&!s1$12Q1hQ35!s:&!s1$12Q1kQ34!s:&!s1$12Q1rQ33!s:&!s1$12Q1uQ32!s:&!s1$12Q1xQ31!s:&!s1$12Q1{Q30!s:&!s1$12Q1~Q2~!s:&!s1$12Q22Q2}!s:%!s1%12Q25Q2|!s:&!s1$12Q2;Q2{!s:&!s1$12Q2>Q2z!s:&!s1$12Q2GQ2y!s:&!s1$12Q2LQ2x!s:&!s1$12Q2XQ2w!s:&!s1$12Q2aQ2v!s:&!s1$12Q2gQ2u!s:&!s1$12Q2oQ2t!s:&!s1$12Q2pQ2s!s:&pQ2sg00lAS3>!|_$4!|e'!#5t%f!y|$?!|k&BO2S3@O2S3A!sK/Q1DQ!#F57XO4S3BO1S3C!#CI$3CQ1G!~X$H!sU;DO2S3E!#34$!t1+MQ1NO1!#:^%!tA%!#D8$3F!sI$RQ!#D-7!sw$GO1!sJ'V!sJ;HO1S3I!uJ03D!#::$3DQ!#G;%3J!sG-^Q!#CV7!st$K!uc&KQ1c!s`%L!tP'f!sZ;MO1S3N!sM'i!sM;OO1S3P!wC1l!sS;Q!u8&Q!#?0&3R!t/'s!sZ;SO1S3T!sM'v!sM;UO1S3V!sM'y!sM;WO1S3X!sM'|!sM;YO1S3Z!sM&!#B&7!sM$[O1S3\!us0!#A}7!sS$]!us&]!us+^Q12!#:Z&8!s];_!#<,+3]!#AgC3`!u'%g00l_S3a!z%&!wa+4O2S3b!#:C$!#?&$3cO2S3d!u;1!#@L/@!ti;eO3S3fO2S3g!yu$fQ!|6%S3h!su'!sx+!#@]-!s_%i!v-&iQ!#A~%3j!#?m+3GQ2SO3S3kO1!t&$i!t&$S3l!#<l$!}C%!sU,D!#@D&3m!#>L7Q!#@57!u<$n!tK%o!#@8/!tN%2S3p!#@8;!}G$!#@2&!uc&3mg00n:S3qQ3k!tj'M!tj$S3rO2O2!tl:b!tl;s!tl%t!tl,3p!#@8;!ta4!#@#%iQ!#??&Q!#?:%Q2!}[<uO3S3vO!#:Q$!#?2&3v!#?2%!{w$q!sb;wO1S3x!u%%yO2!s$KS3zO2O2i211zpB0121Q!#8M%E!#8M+!zu+!#8D${O2S3|!sB'?Q13f0!z>&Q!su%!sp1T!sp&!sZ+!#V0&!zs+}!sE$!#7f%f0!|I%!#7'$!#6h$!#64$!#5k$!#5J$!#4n$!#4M$!#4+$!#3c$!#3B$!~y%!~E%!}O'Q!}J'!}%%!|8+!{c-f0!{b&~O1Q!{W1!{D+!zm1f1!zl%40!zlRQ3qQ3~Q!zY0!z&/40!z&J!x\OO!wb4W!wb0!wO0!#Xv%!wU+!wO~!wO,U!w=-S4!sL%!w@2_!uv0S4!#5E&!vr%2T!vr$S43!vu3d!s^24!vY]g00nT!~51O2S45Q2mQ45!t[$!vn;!v:%!vj~12Q!vV%!v7%44Q!#4<>f0O3S46!#3z146!#3z&!#3Y$!s$Qi221p!vJ$2!y}'I!~a<1GQ1>f!x\$7O!#Cp%!vO6AQ!vOy12Q!#<1'!tO,1!zK'!#;F$!tr%!xQ$8O2!#;M6f0!#9`$49O1S4:!zo2f1!~_44:Q!z`6!sO3!#Pe$2p!wM&S4;O2!s$O!~J1`!wK1!vk%!w14!#cS/^!w`%<!#82$1cO2S4=!wk&!wM{1JO!ub$!#\C&!wP0J!wF,S4?Q12Q!#X{&Q3oQ!#W`+!sb&2Y!w,$S4@!w0,2e!sK+4;O2S4AO2!s$M!~b/o4S4B!|^%O1Q2]Q!s4-!w-KeQ!vjs!vW%!v;2!#A+0!y~$2S4C!vP/!u~Qi231g!v'$3Q3>!up/2c!u~~!u~[a!s2$!xt'4C!xt3!s$O!ul,27Q1g!|dO!#kP%!#<B'!u`{!xi%!#;U$49O2O2Q!#^|&Q!#3K^g010RS4D!ujU!#mn%!up+!uj~2T!xU&1g!#Kb$!uu/S4E!ux&S4F!uY'S4G!s,%HO2S4IO2S4JO2S4KO2S4LO2S4M!v8CQ1m!v3\Q4D!uQ%1!#Gv$9f0Q1pO2S4NO2S4OQ!tMG4!tMf!#q/%!wk$4L!tB7!tD~Q14!s7&!tO&K!tO9!tQ3z!tQx!t\4J!t\;!t^3}!t^~12Q!#tH&!td%I!td=!tf221!tf~!tf,~!tl/H!tl?!ya~!ya-!tn8!#w+$4OQ!#[L'!#[3,!#CR$!#[2>Q!#35$!uS~!uSe1!#Te-pO2S4PO2S4QQ!ui'f0!#r|,!#x^AS4R!ulSg011m!#WM+O2S4SQ2AQ4SQ!xR~!xR5!ug,Q14Q4RO3S4!#cZ&!#EZ3!#_j4!#M6$U!#fD$4U!#Es%!sU'!#_J6!sX%V!#_I$4V!#_I%!#FA%!sO01O3!#FO/Q!#:/+!s$E!#?k0!|J~!|J:!vv$!vh:!#|G$!#z}%!#BX$E!s2$!#L=&!~~%!u[E!s$3!yt%g013LS4W!ud01!#m4'!#~|-@O1S4XO1S4YO2S4ZO1S4[!{R$S4\!x'&4ZO2S4]O2S4^!sp1BO1S4_Q1TO2S4`!|[$T!#^B$4aO2S4b!sU,4_Q1WO2S4c!sM$W!sM&dO2S4!w6%!wB/!sY+gO2S4f!sY$g!sY&!s9$h!sM1!t~$iQ3{O2S4j!s?$!wt$!s2%!s8&!sT+zO2S4k!s{$z!s{&lO2S4m!sM1}O2S4!$0_$}!sM&oO2S4p!sM021O2S4qQ19Q21!sM&rO2S4sQ!xu2!tU%!xpJ4jO2S4tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4!u>$!ui$|O2S4!t~$~O2S50O2S51O2S52O2S53O2S54O2S55O2S56O2S57O2S58O2S59O2S5:O2S5;O2Q4WQ3bQ3{g013!#I0$3g014U!s1+5JO3Q14O4S5<g015oS5=g016IS5>g016oO2S5?O4Q4WQ1LQ5;!s/$FQ1Kg017US5@!z=$!sM$A!#6~&>O2S5B!z-&1oO2Q4P!#Ee%5C!s/'D!sF'!sT$Eg018=S5Fg018YS5!#v%$of1O3pB0000i242Ha!{x$4S5HQ5EQ5F!si'p!#3\&pB1!sF$IQ!tg%2EO2S5JQ!t\+!#[+$c!tS'K!s/'L!sw&!tG%2E!tG,!tA'M!tA02F!tA3N!tA&!}1$5O!tA,4Y!#5s$!}2&!t@'!v0+Q!tI04Y!tI5R!sH&4]!tA1S!tA&1AO2S5T!tA,1AO2Q3{!t0'U!s/'V!t901A!t95W!vw1B!u\3Xf1Q5=Q!y3$9=!x-'O2Q5BeS5YO1S5ZQ5Uf4Q!s3%[Q5Pf7!s3&\Q5Kf:!s3&]Q5Cp-0!#M|$9^S5^g01:>S5_O1Q2kQ5_O1g01:jS5`Q27f!{g$ag01;HS5b!$--%1;fS5cg01<JS5d!s;'=5S5eg01=TS5fQ5fg01>4S5gg01>TS5hQ!sQ&Q5eQ!sG$Q!sB$?8S5i!sB;\S5j!tz%@GS5k!#9}$O2S5lg01@jS5mg01AQS5n!sA$=O2S5oO4g01B4S5pO7S5qg01BTS5r!t27f3O6S5sO7g01C8S5tQ5fO1Q5qO8g01CZ!sZ,gO2S5ug01D<f0f2Q5=Q29g01DnS5v!#_J%9g01ENf0f!wa$vO3dg01F:!u+%f1O3O4S5wi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!yB$8i294__p!s4%9S5x!x;%Q12Q3?f1!#?%$!t;$!yY/8!s+$9S5yf0Q1KQ1Ep+01[O3i2:7__arith!t<$:i2;7__sat10!s7$;i2<6!s7$8!s6$<i2=!s6%6!s6$=i2>!s6%4!s6$>i2?!s6%3!s6$?!s<'@!s<%5!s6$@!sb'A!s<%7!s6$A!t0'B!s<%9!s6$B!tV%Q5AQ5DQ5HQ5IQ5JQ5LQ5MQ5NQ5OQ5QQ5RQ5SQ5TQ5VQ5WQ5XQ!{x$Q!{q$Q!{j$Q!{c-Q27Q5^Q!{\2FYS5z!sA$!{b$2O2S5{f1g01G7S5|!#kI$4Q!{n&Q5c!yi7Q!{P9Q!z?:4O6S5}Q!{i9Q!{d$Q5oQ!{O$GU!s4$!{m%>O2S5~Q!{`&!$I>%2O3O4Q!{_$60O7Q!{7'60O8Q5uQ5w!z4%!z$%!yw%!yo'C4__x!#A4$C!yu&61!vM,12f2!#ex$48O2!z#$f1!#i+%!#An%!z-2C!z4&62f0Q1FQ1I!z7+!yC%:!xI%!xe%!y%%!yE%!yQ/!yG/!y=/!y3/!#;p$4^Q5:!s/$\Q4]!yG1!y;/!yS/!yG8K!yG$P!yG%!y>3Q!xw&!xu,!x%>g01H8S63!s1&[S64!x1$~g01I>S65Q4XO1O3S66O2Q5mQ5l!x-&!wt;Q4\f0!v\q!vH~!vHMQ5lQ5mQ66!uvD]!uvs!yT&bQ59!s/$`Q4a!#3uq!v84a!#3LZ!va?!y~$Q!yy'Q65Q1@!yt%7O2S68!yw$o!#3#'9Q5s!#3&-9!#3&B!~t':!#9k+13Q4_f0O2!#9r&4_!#9r96;f0Q4aQ1Tp+01SO3!x3q!ww~!wwas!#8&Bg01I\S6<Q67!wa+=!w^/=!w^K>!w^+f1Q3@O2Q19f1!#D~2!wW+?f0Q4`!wW{!|d&eQ58!s/$cQ4d!wkkQ6:Q!yf%dQ1Wp+01O!yf~!yf`Q6>Q!w0%c!ty{!#P6%[Q57!s/$YQ1Z!u5l5xQ!#Dd$ZQ1Ip+01K!w0~!w0i1Y!ty{!w0&eQ56!s/$aQ1d!#8x~!#8x{!#Dr%^!#?[%!#8b+@!#8b1@!#4&H!#8_+4<!#KL'^!#8X8f0Q1dQ1`p+01G!#8U~!#8U~!#8Ut!wO$!w]%cO2!wW+A!wT/A!wTRf1Q!$/p$3f1!s}$!wT9a!wT{!#8R%hQ55!s/$fQ4g!#8RtgQ1gp+01C!#8R~!#8Rhf!ty{!w0&jQ5!s/%iQ3{!#8Rl!#IN^!#EM%!#LFDi!#LFt?O4S6BQ4WQ1rQ53!s/$nQ1q!#;dtqQ1mfz!#4|~!#4|~!#4|u6<!#KO0bO1!#WB,C!#5+-C!#5+UN!#F['p!#5+:n!wYx!|w,2Q!yq%4jQ51!s2'mQ50!s/$kQ4l!#5AtlQ1zfn!#5>~!#5>hk!tvx!wB&pQ4~!s/$nQ4o!w&uoQ1}fj!w&~!w&jn!tvx!w&&sQ4}!s/$qQ4r!w&urQ21ff!w&~!w&jq!tvx!w&&QQ4|Q!#xz$4PQ5<Q!#xA&4TQ4{Q5=Q27Q4R!#yG$4jQ4z!#3l%3dQ4y!s`&3c!s`/2LQ4x!s/$JQ2K!#;,s2KQ2IfR!w~~!w~b1Q62f0Q2JQ1I!ty%!#h8w2XQ4w!s/$QQ2W!s/$OQ2P!#=Em!s%eQ!#k}$!#>56!#oJ$!#CK$f!s6+!s+5`Q27f3O2f3!sT'O4f2!s2-3!s29O4S6D!#p5p5O6S6E!s[R6O6S6F!s[R7O6S6G!s[R8O6S6H!s[R9O6S6I!s[R:O6S6J!s[R;O6S6K!s[R<O6S6L!s[R=O6S6M!s[R>O6S6N!s[R?O6S6O!s[R@O6S6P!s[RAO6S6Q!s[RBO6S6R!s[RCO6S6S!s[RDO6S6T!s[REO6S6U!s[RFO6S6V!s[RGO6S6W!s[RHO6S6X!s[<!s=Qq!t4;IO6S6YO7!sF;JO6S6Z!sF=KO6S6[O7!s$K!#La'!#5i:!#Mj?!#~#$?Q1\O1O2g01JCS6\!s>,2CO1O2S6]!#M|'^Q!$-O-!#M|GCi2D4__x3!s4$D!#N8$i2E4__p!#~Z$Ei2F4__p!sH%Fi2G4__p4!s4$Gi2H4__p5!s4$Hi2I4__p6!s4$Ii2J4__p!t<%Ji2K4__p!tD%Ki2L4__p9!s4$Li2M5__p1!$56$Mi2N!s5$!$-s$Ni2O!s5$!t]%Oi2P!s5$!t^%Pi2Q!s5$!t_%Qi2R!s5$!t`%Ri2S!s5$!ta%Si2T!s5$!tb%Ti2U!s5$!tc%Ui2V!s5$!td%Vi2W5__p2!td%Wi2X!s5$!td%Xi2Y!s5$!td%Yi2Z!s5$!td%Z!#=VU!s%5!#=h+12f3Q12f4Q12f5Q12f6Q12f!s?$8Q12f9Q12f:Q12f;Q12f<Q12f=Q12f>Q12f?Q12f@Q12fAQ12fBQ12fCQ12fDQ12fEQ12fF!$B>&2Q3?fGO2fHO2f!$Tw?!s$1!$N~%2f3O3S6_!$3]%!$+U-!$+[6D!#Tm$!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zf0!$DF;!$EN+r!$>c$2r!%62%!s$'S6`Q2WQ2PQ2LQ!%I7%!sX%=!sX&=!%6d&6aQ2;Q25Q4sQ4pQ!$G#%!$F|$w!$?j%w!sS+b!sD-t!sD&t!sD+c!$M7&!sG%j!sG&j!sG+dQ4hQ1eQ1[Q4eQ4!st+[Q!%Vs,4Z!sS%eQ1LQ1CQ2SQ1TQ2Np+01dp,2ErOL!#G|p!#G_~!#G_m!#FS[!#F8<!#Eu<!#EZ<!#E?<!#D|<!#Da<!#DF<!#D'<!#Ch<!#CM<!#C2<!#Bo<!#BT<!#B9<!#Av<!#A[<!#A@<!#@}<!#@b<!#@Gj6Y!#e<R2D!#e</fO7Q6ZO7Q!#@3n!#?<,6f!#?<J!s+$!#?4%!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!#<~~!#<~~2Q12fG!$q2$!$`A$!#=,S6_Q19f2!$Ri0!#<y~!#<yh!#<>%O!#<>%!#;{46bQ!#;E$!#;&4!#:g~!#:g1O4Q2U!#qlq27g01JjQ5_g01KJg01L6!s;%L_S6g!s1%MHg01MgS6h!#J;%NF!s?%No!s-%OP!$IX%Q!sY$Q6hO2O3O3g01OnO2!#;2&O3!#[m2!#[s/2!s6'a!#[N-!#[\$!#\4:{!#[y/!s2F!$M9Cg01PZ!#5o8!#MXE!%mk$<!%rn+2Q6\Q!#MM,iO6!#5[Ci!sH,}!#5[O9!#3?,!$oH$f1!wL$Q>!}?%!s=&1f2O3f4!}Y@!~e$V!{=%f=!{7%5!{7q!$\V$!#c|%aQ4vf=Q4WQ4EQ4uf9!s<$oQ4tf5!s1$pQ4jf1Q6BO4!s$SQ!$m/~!$m/r!t%$!#6kD!s$3eQ3wp,3EagO6Q3ep,5EstrmO6Q3_p,4Esk2O6Q3]p,3EskO6Q3[p,3ErsO6Q3Y!sH$trO6Q3Wp,3ElvO6Q3Up,5EpastO6Q3Sp,4EeofO6Q3Q!sl$!s=$Op,4EhowO6Q3Mp,3Ed!sl$sp,4Eou!sI$np,3EinO6Q3Kp,2E!sR$D!si$zO6Q3up,2EpO6Q3Hp,3EfdO6Q3Gp,3Em!s1$Cp,3EnxO6Q15Q3BO1p,3EhvO!%c\$!$\D%Q15!%^v5g01Q[S6j!s>6S8S6k!s>3Q!sQ5Q!sL5g01TU!sN43ap,1XO5S6lO4g01V3!tb9Q6lO4S6mO1Q1DQ!s-%4O3!%_\5!sP$!%_P5!s>%!%Re4!sV&H!s>:_!sn:\!s>:b!sn:f!s>8g01WOS6n!s[:i!t3:q!sV:!uS;s!s>:v!s>:y!s>:|!t^:0!s>:3!s>:8!s>:<!vC;XlS6o!s[:@!s>8OKS6pO4!ya8!s>$S!s>:V!s>9!yO7p!yO:p!yO:p!yO:p!yO:p!yO:pO4Q!yJ7p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:p!yJ:!v>$o!s>8g01Z!%'/,g01[g!sI-!yc7pO4S6qO!%'k3Q!s;$!%co/6qO3g01]C!s:2O7OKS6rO4S6sO1S6!#[o%6!#[o&!#7:0DQ!sL%u!#[G$6u!%nq;Q!sz%vO2S6wO!%np8O!st&x!st&x!%nx%!#<Y%!{n7!s{$y!#=M+V!sI8!sF&!u,'6v!uK&v!uK5!%nj6!t5&z!te&z!%ni%!tB'f!sV:{!te,i!teG!{F7!so$|!t}&|!%ke%!s|'s!s|?!%nP6!sF2y!sFB|!sFA!{~7!uL5!|47!uL$}!uL&}!uL-!%NJ%8!sY8!%75+6}!%9xC!tq&<!tqH!&0Y,!|f8!t~$~O3S7!&%s$Q7!#SJ&!sn1!}%0!sV$!$QF%71Q!{\1!sY+M!sY42!t1&2!%5p'!%ma&6y!%eT$73O1!s|$2!s|$!#IX$!v_&!sR+vQ!%n5%7!&,[8!#8,7rO4!tt%!%n-,!tD%2S75!%f@<6v!%Z_374Q3qQ73!t^'{Q!%K1+!t]8b!t]F75!%fs<!tR3!%mwN!t9%3S7!%`w276!%ms?!yd&O2!s$SeQ3=!s&$i2[6HagainpB012[i2\5Hple!s5%\f1f0O2n20!ub'12!s/&i2]1!#^6$]i2^5Hpath!s5$^!sZ=!sU'_7Hout!t3'_!sW+1!sW;`6Hin!sV'`!sVEa5Haout!s5$a!sU'1!sU<b5Hn!sU'b!t+Ec4H!vN'c!sTEd4Herr!s4$d!sTEe5Hseek!s5$e!sUEf5Hski!%fK$f!sUEg6Hrese!u`%g!sVEh6Hstra!sV%h!sVEi6Hlevel!s6$i!sVEj5Hpas!t,%j!sUEk4Heof!s4$k!sTEl6Hstar!t+%l!sVEm4Hhow!s4$m!sTEn7Hdirec!t,%n!sWEo5Hwan!sU%o!sUEp5Hsize!s5$p!sUEq3Hfd!s3$q!sSEr5Hmod!t&%r!sUEs4Hpos!s4$s!sTEt5Hnex!u^%t!sUEu5Hhav!tZ%u!sU?2!sU$v3Hg'!s3$vi2w2H!%ci$wo").
Qed.

Lemma rw_api : api_ok (Some g) -> api_ok (Some (rw_res X)).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzRewindP ()) [] "#'Gjp%1p%2p%3p%4p%5p'2g01^]S10p,3ptrp,2DSp,2ISg01`?S11g01`a!sC3O3S12p,1gO2S13O4Q12g00RYS14g01b>S15Q12O1S16Q11!sD%jWS17p,1XO1O2S18!s?%f0O2O3g01b`Q16Q12!s+$5!s/$2f0f0g01Q[S19!tn6S8S1:!s>6c=!s;502HS1;g01TU!sC6l_S1<!tj$5S1=O5S1>O4g004CS1?!sV3Q!sC&A8S1@!sC;BUS1A!sC;g\S1B!sC;:]S1C!sC;D0S1D!sC;aiS1E!sC;dbS1F!sC;EMS1G!sC:1WOS1H!s`;FlS1I!sC;i9S1J!sC;HHS1K!sC;IfS1L!sC;KBS1M!sC;L_S1N!sC;N=S1O!sC;O^S1P!sC;Q<S1Q!sC;SQS1R!sC;UkS1S!vz;XlS1T!sC;ZHS1U!s=,g01[gS1V!s8/0XcS1W!sg8S1XO3Q1;g00Z@S1Y!sE/XO3g00[]S1Z!s=41]CS1[!s=2O7OKi201oi211gn10112000021012101i221epB0122Q!~9+1O2f0O6Q14!~,$!~[&f1O3!s93!~a%d[S1\!s>/!#3?$1QS1]g01e7S1^!ua3f0O4Q!sE$fYS1_!sE7g01h;S1`!sB7O2O2i232g'!u3$3f4p,1gg015oS1aQ16Q13O2O2Q1]Q!tK5p,1gO4S1b!sE$_!sE;cQ!tK5!sB'dO2S1e!t/&bQ1e!t89!v1+!ud$!t:6!sG0`!sD>O2O2S1ff0!t=-cQ1dQ!s:%cQ1dg00lAS1gg00S3S1hQ1;Q1h!w+$0]:S1i!x,$!s=%;O3S1jO1S1kg01i]S1l!sA$hQ14g01j7S1mQ!zr/Q!zm5!ti$4S1nO3S1og01kVS1pf0O1O3i243off!wd$4O2S1qpB1000S1r!u1$!tW%@!sy;sg01m5S1tO3S1u!y?%nTS1v!v@5!#9X3Q!#9S4!sLK=O4S1wg01V3S1xf1g008cS1yQ!#9D4!tx'zO1S1{!vo&|Q1sQ!#964!sR'}Q!#956!tC$~Q!#934!s]&20Q!#924!sB'1Q!#916=O4S22Q!#9/6!sA$3Q!#9,4!sx'4Q!#9+4!sB'5Q!#9'4!sB'6Q!#9&6!t=$7Q!#9$6!sA$8Q!#8~4!sx'9Q!#8}6!s]$:Q!#8{6!sA$;Q!#8y6!sA$<Q!#8w6!sA$=Q!#8u6!sA$>Q!#8s6!sA$?Q1<Q!#8W4!u7'@Q1nOKS2AO4Q!y2&!xq8!sG$20Q!x<9!se%F!s\:4Q25Q!wC9!s_%K!s_:!v|8!sY%N!s>:O!s>:P!s>:Q!s>:R!s>:<Q2@Q!#<%-Q1oQ1;Q!#;K0nO3Q!#;F0!s8$[!s82S2BO7S2COKS2D!#6}%!#5X&20!}g%2EO1S2FQ1kg001lS2Gg0208S2Hg020US2!#AY5!#3v[wQ1xf3Q!#33&2J!y#'~!xj&22Q23!x@,27Q28Q29Q2:Q2;Q2<Q2=Q2>Q!z4%!ys+KO4Q!sr,!ys6K!ys@K!ys:K!ysCK!ys:K!ys=K!ys:K!ys:K!ys:K!ys:K!ys:K!ys+2CO!s3$;O2Q20O2!#:3$!s+%!y8$q!#:<,<g0222S2LO3S2M!s<$5g00n!~N&g00g<S2NQ1hO1O2S2OO1S2PQ2@g01C8S2QQ!s9%RO3!#;C%2SQ1]g023TS2!#Dm4!ze+k!ze'!z=t2!z=,U!z=iVO4Q!sr,!z=6V!z=@V!z=:V!z=CV!z=:V!z==V!z=:V!z=:V!z=:V!z=:V!z=:V!z=6!y$&g00n:S2WQ2E!#4I+21O3O2S2XO2!s$,!zb'!zY%sg00]SS2YO3S2ZQ1]Q2W!sg'6g010RS2[O3S2\!{6,26g0256S2]O3S2^!s?-!t`%S2_Q2F!t<%S2`!s{14g01OPS2ag007YS2bO1O3Q2WQ2_!sI-06VS2cQ!sD%!sn%d!t6$j!st19!t?$!s4,!sZ+S2eO2S2f!#7T-f1!tm&gO1S2h!s\'HQ1{f2O2g00:@S2iQ2cg0074S2j!ss%1S2k!~C$S2l!w6'!tU$X!t+$]g005]S2mQ1;Q21O2Q2mQ21g0069Q2k!tb$jg008>S2nQ!s%&!s~&o!s,%pO1S2qO2S2r!uc%s!t-$GQ1;Q1}O2S2t!un01<Q1<O3S2u!vX$M!s@/g026QS2v!v5+!s9$84S2wO3S2x!t/%yO2S2z!s{$EQ14g029!#Hr,O2S2{Q2Bg02;3!s=1|O3S2}!#45&~!sh$FQ1l!sG$!#3$%4Q!sd'<P!sd,f0O3S30O3i251ipB0125O2S31!ss&32!ss$!#50$0f>S33Q!#Jh%!v&&f0!v{$f0!vr%!s%:!vy$!s$22O2i261c!tD$6S34g00`LS35!|s%!#3@7DO4O2O3!z/15Q2a!yy&!s9,1;!|v$36!sR$x!s+$eQ2^!|{'S37!wR'J!t68!sh&!s$?!sp%!u?%71z!u?$7Q1g!s|$!#Jv9gO4S38O1S39!ve&!#MK%u!s+$!#LrnwQ1xQ1;!|q'3:!#8cg3;O4Q!sr,!#8c4!sG$!#8c;!sD$!xI6!s\%!#8c=!s_%K!s_:!#8c7!sY%N!s>:O!s>:P!s>:Q!s>:R!s>:!#8c'S3<O4!}K'kQ2GQ2H!#>=tQ1;f3!xX&=!xXi>O4Q!sr,!xX6>!xX@>!xX:>!xXC>!xX:>!xX=>!xX:>!xX:>!xX:>!xX:>!xX:>O!#ETP2S!s+$!#DN4!y:'!#DN|Q1;f2!y7&?!y7i@O4Q!sr,!y76@!y7@@!y7:@!y7C@!y7:@!y7=@!y7:@!y7:@!y7:@!y7:@!y7:@O!#DN;Q!#D37!#Cx%!#C%$!#B?-f!y51H!x;%2Q!#A76!#@;%!#@0$!#?9$~Q1]Q!#=f,Q!#=a$34Q!#<`>3<!#<`+!#<:$!#;~>!{'%!#;~M!#;y0!#ah6gO4S3A!#;q04Q1hf0Q1tO3S3BQ!#;~yQ3!#FH$S3Cf1!|;fDO4Q!sq+!|:6D!|:@D!|::D!|:CD!|::D!|:=D!|::D!|::D!|::D!|::D!|::D!|:0S3EO!#;}~Q1wQ3Cf3!xIfF!xI%3!xI;F!xI@F!xI:F!xICF!xI:F!xI=F!xI:F!xI:F!xI:F!xI:F!xI:FO!#;nj!y'&!#;nz3Cf2!y$fG!y$%2!y$;G!y$@G!y$:G!y$CG!y$:G!y$=G!y$:G!y$:G!y$:G!y$:G!y$:GO!#;_Q!#8E&2Y!#Og%!#;iD!#7i%2S3H!#;m,S3IQ!#;puE!#;pOEO!#;p^!#t46gO4S3J!#;p4Q3A!#;q%KQ!#;qt3CQ3Af1!|>cL!|>$!sq&!|>6L!|>@L!|>:L!|>CL!|>:L!|>=L!|>:L!|>:L!|>:L!|>:L!|>:L!|>0S3MO!#;c~!#;c$Q3Af3!xIcN!xI+3!xI8N!xI@N!xI:N!xICN!xI:N!xI=N!xI:N!xI:N!xI:N!xI:N!xI:NO!#;cj!y'&!#;c|Q3Af2!y$cO!y$+2!y$8O!y$@O!y$:O!y$CO!y$:O!y$=O!y$:O!y$:O!y$:O!y$:O!y$:OO!#;cVQ3AQ2YO3S3PQ!#;g=!#;E5GQ1;f1!$4`$!#;L`M!#;LOMO!#;L^!$/{6gO4S3Q!#;L/!#;>|Q3JQ1~f1!{q]R!{q'!sq$!{r6RO4!t-%!{q7R!{q:R!{qCR!{q:R!{q=R!{q:R!{q:R!{q:R!{q:R!{q:R!{q0S3SO!#;>$h!#;>~!xI+3!xI]T!xICTO4!t-%!xI7T!xI:T!xICT!xI:T!xI=T!xI:T!xI:T!xI:T!xI:T!xI:TO!#;>5f3!#;=T!y&&!#;=~!y#'2!y#]U!y#CUO4!t-%!y#7U!y#:U!y#CU!y#:U!y#=U!y#:U!y#:U!y#:U!y#:U!y#:UO!#;==WQ2g!#Ok%1!$%}&3V!#8v4Q!#;D%WQ!$%W$!$%D$2_Q2h!sM%Q1!#PE?3HQ2iQ2kf2O2!#e0-3VQ!#;w0Q3JO2S3WQ!#;{+gQ!#|v&!s5$hQ!#|8&Q!#<5QS!#<5OSO!#<5^!$Dn6gO4S3X!#<5~!#<53Q3Qf!|i[Y!|iC!sG$Qf!|i9Y!|i:Y!|iCY!|i:Y!|i=Y!|i:Y!|i:Y!|i:Y!|i:Y!|i:Y!|i0S3ZO!$A+03Q!#ic%[O1S3\!#<K~!#<K&Q3Qf3!x_Z]!x_C!sG$Qf3!x_8]!x_:]!x_C]!x_:]!x_=]!x_:]!x_:]!x_:]!x_:]!x_:]O!#Pc63Q!#<LT!yA'!#<L~!#<L$Q3Qf2!y$Z^!y$C!sG$Qf2!y$8^!y$:^!y$C^!y$:^!y$=^!y$:^!y$:^!y$:^!y$:^!y$:^O!#<L?3[!~i+f!#<L%_!#954!#<L;3\!sM%Q!#<LH!zH$S3`O3S3a!t%%S3bQ1]Q3_!sW$]Q2m!#QL&2mf1Q!$<6$!sH$!#<a,3[!#<a'S3c!s8$\!#<d'S3!tW$!#<gNZ!#<gOZO!#<g^!$Y]6gO4S3e!#<g~!#<g6Q3X!},%f1!}+Qf!}+C!sG$!t-$!},7f!},:f!#RT$!}+<f!}+:f!}+=f!}+:f!}+:f!}+:f!}+:f!}+:f!}+0S3gO4!zd&!#<Q~!#<Q+!xI,3!xIQh!xICh!xI@h!xI:h!#RT$!xI<h!xI:h!xI=h!xI:h!xI:h!xI:h!xI:h!xI:hO!#<Qj!y'&!#<Q~!#<Q+!y$,2!y$Qi!y$Ci!y$@i!y$:i!#RU$!y$<i!y$:i!y$=i!y$:i!y$:i!y$:i!y$:i!y$:iO!#<QJQ3X!#<R$j!#8x4!#<R9g!#<R0W!#Rk+!$L,&S3k!#S-2!$Sw+S3l!$tA%!#g2-!#<a$!s8$!#<a&Q3X!$RO$3X!#<c%S3mQ!#<f2!#<Z$!#<NSg!#<NOgO!#<N]2[!#<5~!#<5?Q3eQ25f1!|hKn!|hCn!|h@n!|h:!s\$!tX&!v}7n!|h:n!|h=n!|h:n!|h:n!|h:n!|h:n!|h:n!|h0S3oO!#<5~!#<5=!vo&3!xIKp!xICp!xI@p!xI:p!xI+3!xI8p!xI:p!xI=p!xI:p!xI:p!xI:p!xI:p!xI:pO!#<5j!y'&!#<5~!#<55!wN&2!y$Kq!y$Cq!y$@q!y$:q!y$+2!y$8q!y$:q!y$=q!y$:q!y$:q!y$:q!y$:q!y$:qO!#<5<!#;w@!#;>'[!#9Z$!s6+]!s6-Q3e!#^'%rQ3\O2S3sO!#<D1!vh$!$aL'2WQ3r!s?-!$i</3tQ!#<C=!#<$lo!#<$2!$bt'!u[%2!u[$O!#~P0!xw7oO!#Qk^;!#<C~!#<CEQ2[!|w%f1!|vBu!|vCu!|v@u!|v:u!|v'Q2[!v~8u!|w:uO4f1!|v8u!|v:u!|v:u!|v:u!|v:u!|v:u!|v0S3vO!#<C~!#<CC!xI,3!xIBw!xICw!xI@w!xI:w!xICw!xI:wO4f3!xI8w!xI:w!xI:w!xI:w!xI:w!xI:wO!#<Cj!y'&!#<C~!#<C;!y$,2!y$Bx!y$Cx!y$@x!y$:x!y$Cx!y$:xO4f2!y$8x!y$:x!y$:x!y$:x!y$:x!y$:xO!#<C_!wQ$[O3S3yQ!#<7'2[Q2]O3S3zQ3sO2S3{O2S3|Q1]Q!#;]-3lQ!#;]{v!#;]8!#;Z'!#=B&Q3z!#;bEvO!#;bYg011m!sp,O2S3}!%FU8gO4S3~Q3}Q!|d&!%GC+Q!%G>1f2O3S40Q!%Fw&!%Fp'4!$#=,!#<q~!#<qAQ1;!}M;f1OKS42!}LB!sG%!}L;!sD$!xb6!s\%!}L>!s_%K!s>:;!}M7!sA%N!s>:O!s>:P!s>:Q!s>:R!s>:!#4w$!%@'/!xu/1O3!%@92!s:%Z!s73[!s71O7OKS43O!#=m~!#=mL!yE?3OKS44!yEC4!yE@4!yE:4!yEC4!yE:4!yE=4!yE:4!yE:4!yE:4!yE:4!yE:4!yEF3!yE63!yE33!yE33O3S45O7!#>l@41Q!#>l>!z&'!#>l~!#>lD!z#?2OKS46!z#C6!z#@6!z#:6!z#C6!z#:6!z#=6!z#:6!z#:6!z#:6!z#:6!z#:6!z#940!yq42!yq32!yq32O3S47!yq,!#?]E!#?'42W!s/$!#=Q$;!%=m,48O2S49Q!#?ID[Q!%9~$47Q2|!$=2/\!%:M645Q30!#<d%5!#>{+!#@-O43!#@-848Q3zO2S4:!s}%S4;!#?}<!|d%!#?}R1Q1gQ2PQ2RQ2!vr$!#?S@Q3~O3S4<!#?T5=!tr'>Q!#?W~!#?W\f1Q3~OKS4?!~7C?!~7@?!~7:?!~7C?!~7:?!~7=?!~7:?!~7:?!~7:?!~7:?!~7:!s>$<f1!~62<!~63!x~$!%X[0!s8%[!s82S4@O7S4AOKS4BO!#?Q~!#?Qdf3!y?&C!y?CC!y?@C!y?:C!y?CC!y?:C!y?=C!y?:C!y?:C!y?:C!y?:C!y?:!s>$<f3Q4A!#>RA=Q1]Q!%Wl$2Pf2Q!%W<,4DQ!#>h9!yA&!#>h~!#>h\f2!y>&E!y>CE!y>@E!y>:E!y>CE!y>:E!y>=E!y>:E!y>:E!y>:E!y>:E!y>:!s>$<f2!y>-!#=wW!#=YP@!#=Y,S4FQ!#=\<@!#=\5S4G!tA$!z\$!#=_HB!#=_2!#=H?BO!#=HU0!$$H&!#n8$!t&$]Q!#<d~!#<d;f1!#GtER!|3&H!|3CH!|3@H!|3:!s\$!tX&!w&7H!|2:H!|2=H!|2:H!|2:H!|2:H!|2:H!|2:!s>$!vP$!#;n$IO!#;n~!#;n@f3!xINJ!xICJ!xI@J!xI:!s\$!tX&!xI7J!xI:J!xI=J!xI:J!xI:J!xI:J!xI:J!xI:J!xI0O!#;nKQ2R!#;o/!~>$!#;o6!yB&!#;o~!#;o8f2!y?NL!y?CL!y?@!%0Q9!s\%!tX&!y?7!%0P9!s>%!y?9!%0P94!%0P94!%0P94!%0P94!%0P94L!y?6!#;o{!#;X$!#;+%!yq$!#;+HI!%ch/3kQ2g!$%P$!#;4?IO!#;4U7g013LS4M!#;$~!#;$<!#<T'!{JMN!{JCN!{J@!%3R9!s\%!t^0!w&7!%3W9!s>%!{P9!%3W94!%3W94!%3W94!%3W94!%3W94N!{P0S4OO!#;4F4OO4S4P!#6>B!#6#<!t5&!#6#'!sr%!|q9S4Q!#6w&R!|w~!|w=O!%ma6!xp'!$H_'4S!sA21;O3S4TO2S4UQ!}MCO!}M0S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4b!vM'cO2Q1kp-0g019^S4dg01:>S4eO1Q2NQ4eO1g01G7S4fQ1h!s3$;HS4g!s3+fS4hg01<JS4i!s;'=5S4jg01=TS4kQ4kg01>4S4lg01PZQ!sN&Q4jQ!sD$Q!s?$?8S4m!sB;\S4nQ1hg01@GS4o!v@$;O2S4pg01JCS4qQ4pO4g01B4S4rO7O6Q2QQ4k!t]$BT!s~7f2O6S4sO8g01C!td-lO2S4tg01D<f0f2Q1ag00TnS4ug01DnS4vO2Q14Q!s6$ENf0f2O2Q4vO3dg01F:!tk%f1O3O4S4wi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__p1pB012;S4xp-0Q1jg01Q>S4y!w}%f1!|[+!sK$zf0Q4=f1O2i2<7__arith!sv$<i2=1E!ss$=Q4MQ4RQ4cQ3Kg02=mQ4QQ1\!{E$A!s+$B!#7p$f0Q2Yp,2Er!&Hi%hQ2YQ1tO3p-0Q4dQ!y4/Q!y/&Q!y&&Q4h!w47Q!xK9Q!xF$Q!xA%2cQ!%|-+n!%x<&n!%xH,o!%xH51O1S4{O2Q4q!sn1j!sh-n!s/1p!sn;|O2O4Q4rO7!yV'Q4sO8Q4tQ4w!x1%!w}%!wt%!wl%!wi$!#4R${Q4|O3!wf1f0Q4yf1O2!wX%!s+$=!#;|%=Q3Pf1!w2%1!#3D/!&A57gO4S4}!$@^0Q4}!$'=$4~Q!$@I$S50!#5R,4!|G$0WGS51!#3U,!#a4$;O3S5!$@z0!&A\7gO4S5!sV%!sM&53!#k{,54O2S55!t>$i!tA+2fS56Q38O1S57!#4i$1!yf'HQ39Q57O2Q3`!#G\'58!#7B9!tj+S!tj;9Q1<!$Bz$!tm&9Q2L!s73!&%i+59Q2wO3S5:!#6L%5;!#8M1g02>!v$<<!#8hJ!sW'=O2O3S5>!uD1H!sU;?!&#k35?!#8J%Q1]Q5:!s+$4Q4~O!$/+B!sy%!#9/'S5@O2S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO2S5JO2S5KO2S5L!tN&0Q5LQ4bf0!s1&!z+%5K!s:%!s1%1]Q52Q5J!sN&!s1$1]Q55Q5I!s:&!s1$1]Q58Q5H!s:&!s1$!xt%5G!sv&!s1$!y&%5F!s:&!s1$!y8%5E!s:&!s1$1]Q5;Q5D!sv&!s1$!xI%5C!s:%!s1%!xW%5B!s:&!s1$1]Q5<Q5A!sb&!s1$1]Q5>Q5@!s:&!s1%MQ3|Q4ag02?nS5MQ3yQ3{Q1a!{B$[O2O3!sJ$tQ4`f]Q4MQ1jQ4_!sG&1;O2S5NQ4MQ49Q4^Q5!sF%8Q5N!s_&bQ4]Q1kg017UQ2kQ2qO2S5O!$_y%2kO2S5P!%3?%2q!$`/$1;Q2r!#^Q'5!#AH&5R!sN'!s\$Sg018=S5Tg018Y!t&%f!#r~$000i2>2HapB012>S5UQ5SQ5T!sf'r!#CK,!sF$Vf1Q1ag016Ig019=!t4'O2Q5PeO1S5WQ5QQ4xQ4zf0Q3af4!#5\&i2?7__sat15!s7$?i2@!s7&4!s7$@!s=%!#:Y+3jQ4\fM!s1$mQ4[fI!s1$WQ4ZfEQ4MQ2zQ4YQ5MQ2uQ2y!w2'<!wS'4FQ4Xf!#;L$GQ4Wf9!s1$KQ4VQ2MQ1a!#Tt$O2i2A2_H!tG$AQ1gg00o4S5X!|g%O1Q5=Q!s4-!~g7!&i%$!yx$!#C]C!#L}rf0!#L|W5!%5KB!sG%!#L|:5YO4!tH4!ud65!%5;9!s>%!#Lf75!%5;95!%5;95!%5;95!%5;95!%5;95YO!#U85!#RZ&0121Q4MQ!#7y$!xU~!xU:Q5=!xVYZ!xVCZ!xV@ZO4!tI5!xW7Z!xW:Z!xW=Z!xW:Z!xW:Z!xW:Z!xW:Z!xW:Z!xW7S5[O2S5\O2f!xW$4UQ5\Q5MQ4SQ4T!#89&!#=<%!#3i&;Q5!$r3&1;!sD$n!&?X-S5]O3S5^Q5OQ5RQ5UQ5VQ5WQ5Q!#H#{p!#G=+5]!#F[Z5^!#FP4:!#7r-B!#7a%0!s7$Bi2C6!s7$!sp%C!s<%!#7q&;ep,3EagO4O!$=:8!&]k$p,4EoutO6Q4Ve!sR%!s$5i2D3_H5!t%$Di2E3R1!#rz$Ef1f0O2n20110000!&nD$!s#$i2F1!#8,$Fi2G3_H4!s3$G!sX=!sS'H3R1!#NX$H!sSEI3R1!s3%I!sSEJ3_H!u/%J!sSEK2R8!s2$K!sREL2R7!s2$L!sREM2R6!s2$M!sREN3_H!#5]$N!sSEO3_H!vV%O!sSEP3_H!s3%P!sSEQ2R!tT%Q!sRC!s+$A!y+?R1a!zg$R!sQ%!z[$25p,3EjkO6Q2@p,4EmsgO6Q1np,5EstrmO6Q29p,4EeofO6Q26p,4EhowO6Q24p,3EdrO6Q21p,2E!s;$0p,3EszO6Q1}p,3EfdO6Q1sp,3Em!s1${p,3EnxO6Q56Q1zO1p,3EhvO6Q!#Mt,Q!#O2/!&x-6!#9f]1x!tI$!'$e5=O4S5_O1Q1yQ!s-%;O3!&6%5!sP$!%yO5!s>&!&nA6!sA&D!s>9!#fe$!'#h6!s\$H!s>:I!st:!#;q$L!sD:!#<-4S!t-:T!s>:W!s>8OKS5`O4!vx7!s>%@!s>:A!s>:B!s>:C!s>:D!s>:E!s>:F!s>:G!s>:H!s>:I!s>:J!s>:K!s>:L!s>:M!s>:N!s>:O!s>:P!s>:Q!s>:R!s>:S!s>:T!s>:!$Nz:!y_75`O4S5aO!$O;3Q!s;%Z!s84[!s82O7OKS5bO4S5cO3S5d!#@~%eO1S5f!$DC?5cO3!$D@45g!#lD+!#A3%!{06!t?$hQ1t!#]R%v!sI8!#5;/!{/7!sm$i!u%&jO1S5kQ5f!#nF<!sW%lQ5dO2Q5i!#nF45g!u--S!sf:mQ2LO3S5nQ!#~+$!x97bO4!#~A-5oQ!#o@8!u]'5f!#7r&l!#o@-2WQ5!$LH&5i!}k8!ta$pO3O2S5qO!#w:3!sc'h!&4L+!#b4<!st&r!#b315r!#b3$5s!v<-G!sc:t!wU&uQ5k!tW%!tC05t!$|+05u!s?-!$|+-!v4$eQ!#bl@!tB&v!#bk/v!#bk-w!%:8%!#;r'!#:k7!sm%xO1S5y!#b{31yQ5xO1Q5yO2!%Pq%5i!%f@05!&qw$!%;,&5p!#Y|$5p!%Pj,!&ew%A!tK8!vD3m!#cI'5n!s=0!#c>-m!#c>%z!w-,!yD%2{!~H2!~:${!$R915k!$;[65{!$R99!{&%!#uYG!uH%!z,3H!w=:|!#cg4|!#cg-z!s+$wQ5s!#cgC!|^&!$$>MeQ1fei2S3Her!uj$S!#EE10!#DB%!#Dq@!sL6212Rf3f0O!#Gn$Ff0O1!s<$!sb%=!s+$3Q!'G24Q18O4!':}$>o").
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
  gz_contract psegs gzio_pc stack_of dblocks iblocks env frame FGzrewind f (gzrewind gops f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0)
    (fun r s' m' a0' => res_api f 0 file r s' m' a0' /\ rw_shape r).

Lemma rw_shape_fail : forall r, snd r = -1 -> rw_shape r.
Proof. intros r E N. exfalso. exact (N E). Qed.

Theorem gzrewind_x_ok : gzrewind_x_stmt.
Proof.
  unfold gzrewind_x_stmt, gz_contract, call_contract. intros f file Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [Hf Ha0] Hlo Hsp Hfc.
  subst a0.
  pose proof Hlaws as (Lmi & Lstk & Lssep & _ & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  assert (Hlo0 : 0 <= lo) by (destruct Hst as (? & _); lia).
  unfold gzio_pc, gzrewind.
  destruct f as [g|].
  2: { (* NULL *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file. rewrite gret_mret. apply implM_ret.
    zstep. zstep. zstep. if_lit. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [| apply rw_shape_fail; reflexivity].
    split; [split; [rewrite gzw_wz; reflexivity| exact I]|]. split; [cbn; lia|].
    split; [apply gz_step_same; lia| intros g E; discriminate E]. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  unfold gz_head in Hhead. unfold zs_head, GZ_OFF_STRM in Hzs. subst file.
  unfold implM. apply impl_from_evt.
  zstep. zstep. zstep. br K.
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K2.
  { (* not reading: -1 *)
    zstep. apply evt_done. ileave.
    apply implM_gbind. unfold gzrewind_st.
    replace (negb (g_mode g =? GZ_READ)) with true
      by (symmetry; apply negb_true_iff, Z.eqb_neq; unfold GZ_READ; intros E; apply K2; rewrite E; reflexivity).
    cbn [orb]. apply implM_gret. apply evt_done. cbv beta iota. apply implM_gret.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [| apply rw_shape_fail; reflexivity].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]|]. split; [cbn; lia|].
    split; [apply gz_step_same; lia| exact Hapi]. }
  assert (Er0 : g_mode g = GZ_READ) by (apply mod64_int_eq_l in K2; [exact K2| lia| lia]).
  zstep. rewrite sx32_wz by lia. zstep. brf K3.
  2: zstep; zstep; brf K4.
  2: { (* a fatal error: -1 *)
    zstep. apply evt_done. ileave.
    apply implM_gbind. unfold gzrewind_st.
    replace (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) with true.
    2: { symmetry. apply negb_true_iff, orb_false_iff. split; apply Z.eqb_neq; intros E; [apply K3| apply K4];
         rewrite E; reflexivity. }
    rewrite orb_true_r. apply implM_gret. apply evt_done. cbv beta iota. apply implM_gret.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [| apply rw_shape_fail; reflexivity].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]|]. split; [cbn; lia|].
    split; [apply gz_step_same; lia| exact Hapi]. }
  (* 0x173bc: no fatal error; lseek(fd, start, SEEK_SET) in a 16-byte frame *)
  all: assert (Herr2 : g_err g = Z_OK \/ g_err g = Z_BUF_ERROR)
         by (first [left; apply (mod64_inj (g_err g) Z_OK); [lia| unfold Z_OK; lia| assumption]
                   | right; apply (mod64_inj (g_err g) Z_BUF_ERROR); [lia| unfold Z_BUF_ERROR; lia| assumption]]).
  all: clear K3; try clear K4.
  all: pose proof Hfields as Hfields0; destruct Hfields as (_ & _ & _ & Hf4 & _).
  all: destruct (Hf4 Er0) as (Est & Ehow & Eeof & Epast); clear Hf4; subst start.
  all: pose proof (Hcstk CLseek) as HcL; pose proof (Hcstk CFree) as HcF.
  all: assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply ge_sp_minus; lia).
  all: assert (Hsp16 : bv_unsigned (wz (bv_unsigned sp + -16)) mod 16 = 0)
         by (rewrite Hs16; replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia;
             rewrite Z.mod_add by lia; exact Hsp).
  all: pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss; unfold GzContracts.owned, gz_allocs, fp_of in Hss;
       cbn [map] in Hss; apply Forall_cons_iff in Hss; destruct Hss as [HsA _]; cbn [fst snd] in HsA;
       unfold GZ_STATE_SIZE in HsA.
  all: pose proof (keep_intro _ Hf0) as Kf0; clear Hf0.
  all: pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU; pose proof (wmono_refl psegs m) as WM.
  all: carve_frame 16%nat Hst.
  all: zstep; zstep; zstep; zstep; rewrite sx32_wz by lia; zstep; zstep; zstep; zstep.
  all: lazymatch goal with Hm : mem_inv psegs ?m1, MU : munch _ ?m0 ?m1, WM : wmono psegs ?m0 ?m1 |- _ =>
         pose proof (Lpush c s m m1 (owned (Some g)) sp (wz (bv_unsigned sp + -16)) tp lo Henv ltac:(rewrite Hs16; lia)
                       ltac:(eapply munch_weaken; [|exact MU]; intros x [Hx _]; cbn [outside]; split; [exact Hx| exact I])
                       WM Hm) as Henv1;
         pose proof (Lloc c s m m1 sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia])) as Hfr1;
         pose proof (rw_stk_keeps c s m m1 (owned (Some g)) sp tp lo Henv MU WM) as Kt1;
         clear MU WM; rename m1 into m1'
       end.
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
  all: replace (ret_pc (wz 95700)) with (wz 95700) by (apply bv_eq; vm_compute; reflexivity).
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
  all: assert (Kt12 : keeps psegs (fp_of addr (owned (Some g))) m m2) by (eapply keeps_trans; [exact Kt1| exact Hkp2]).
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
  (* 1.4: pad0's junk and again runs as word cells, for gz_reset's 4-byte stores *)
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
    pose proof (wmono_refl psegs m2) as WM3;
    zstep; zstep; zstep; br K5;
    zstep; zstep; rewrite sx32_wz by lia; zs0; zstep; zstep; zs0; zstep; br K6;
    zstep; zs0; zs0; zs0; zstep; zs0; zs0; zstep; first [if_lit | idtac]; zstep;
    zstep; zs0; zs0; zs0;
    (lazymatch goal with Hm : mem_inv psegs ?m3, MU : munch _ ?mA ?m3, WM : wmono psegs ?mA ?m3 |- _ =>
       destruct (Lown c st2 mA m3 (owned (Some g)) (wz (bv_unsigned sp + -16)) tp lo Henv2
                   ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                         unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                         destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                   WM Hm) as [Henv3 Hfr3];
       pose proof (rw_k176 g (rw_res (rw_X g)) mA m3 eq_refl (fun iv H => H) Hdisj MU WM) as Kt3;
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
  all: pose proof (wmono_refl psegs m2) as WM3.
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
  all: lazymatch goal with Hm : mem_inv psegs ?m2a, MU : munch _ ?mA ?m2a, WM : wmono psegs ?mA ?m2a |- _ =>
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
  all: replace (ret_pc (wz 95812)) with (wz 95812) by (apply bv_eq; vm_compute; reflexivity).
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
  all: pose proof (wmono_refl psegs m3) as WM4.
  all: zstep; zs0; zstep; zs0; zs0; zs0.
  all: lazymatch goal with Hm : mem_inv psegs ?m4, MU : munch _ ?mA ?m4, WM : wmono psegs ?mA ?m4 |- _ =>
         destruct (Lown c st3 mA m4 (owned (Some (rw_gS g))) (wz (bv_unsigned sp + -16)) tp lo Henv3
                     (munch_weaken _ _ _ _ (rw_own_sub g (rw_gS g) _ _ eq_refl) MU)
                     WM Hm) as [Henv4 Hfr4];
         pose proof (rw_k176 g (rw_gS g) mA m4 eq_refl Hinc2 Hdisj MU WM) as Kt3c;
         rename m4 into m4'
       end.
  all: assert (Kt : keeps psegs (tail2_K addr dblocks iblocks (rw_gS g)) m m4')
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
  gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms' ->
  gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R' r s' ms'.
Proof.
  intros A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R R' r s' ms' HR Hp.
  destruct Hp as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 &
                  E & H1 & H2 & H3 & H4 & H5).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  apply HR. exact H5.
Qed.

Theorem gzrewind_ok :
  gzrewind_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof.
  intros f file Hroom Hapi. pose proof (gzrewind_x_ok f file Hroom Hapi) as H.
  unfold gz_contract, call_contract in *. intros.
  eapply implM_mono; [eapply H; eassumption|].
  intros r s' ms' Hp. eapply gz_post_mono; [| exact Hp]. intros r' s'' m' a0' [Hq _]. exact Hq.
Qed.

End GzRewind.
