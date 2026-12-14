(* SPDX-License-Identifier: MIT *)
(** * GzBW.PGzvprintfB — gzvprintf on gzio's both image (zlib 1.4): the stitching and [gzvprintf_okA] *)

From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac Arr ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzZFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3 Require Import GzVLists.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA GzSzA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzU Require Import UTrap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import PGzflushB GzVacateB PGzprintfB PGzvprintfWB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGzvprintfB () := KReplay.lz_vm "##urI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2Gz6GzDefs4gzst00I47Corelib4Init9Datatypes4li!sF17Numbers7BinNums1Z00C!t_g;GzContracts5gz_ok!tc25Logic2eq!t?j!ux'zlen!swo6b_data!trpg_in!v,83and00C56Stdlib6ZArith6BinInt1Z2leK!x%?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!tS=opp!z7t7POS_MAX!x~px_have!syo3g_x!v\G1!u>rnex!y+>mul!t>pg_siz!vVp5x_pos!yLt6in_int!usrmode!#3Kqfd!trrwa!umq8g_direc!s{p5g_how!sxo7g_star!ttseof!wfrpast!uorleve!~Fp:g_strategy!tyrrese!}Lsskip!syseek!#B_<bool!#=x=3eqb!zEsrr!sxps_ain!vRstrm!syps_nou!yCqs_aoutC!#C=7no!}NqGZ_READ!szh5GzRel8out_li!#@Gp5g_out!{S,5Lists7ListDef6Forall00C!{t;3sn!#:arpath!#3~qag!{Wr7set!#@Hk!sz/!tvwinb!#QXn3gzx!#QW>prod00!t@o5gzbuf!tB>6option!tDq6gzstrm00K!s{n!#U5$1!#4278eq_ind_r!sD87and_indK!#Q+;!#J{h!#Gn-:err_result!#UR9x!#URp!zn$msg!szt!#<1q8set_have!v59or!v5q;Z_MEM_ERRORC4!#?_%9micromega;ZifyClasses7rew_iff!tg3Peano2le!{5j!#[c2fn0D!t#{H!#BJ;6of_nat!v1B5mkrel!#3C;3nat!#CV44Znat5Nat2Z6inj_!#ZV-!#^<11!sb>9is_nonneg!u;<>pow_po!sN'!yh84True!#EK=:pow!sf9!u^,:comparison!sp>7!sL%!ud3!#b_21I!w:5:ZM!wE,!s|$!xs$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#:t<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!#9|3!#M521!sxA=!sx0C!xo<4fi!t9>!{7/2!yz@2!y\F8!sJF5!w{E!t9G!wx=!#@W&!uEA3!tUE!txF6!sIE7!#g{=N!ts8!z^65!#3QA!sm7!#3Q:!tAE5Psatz!uS8!sO84!u|>3Pol01!#jw?3!t6K2K!#9v?!sEB1!vBN!#3=I1!zgF7!#:'75False!#7AG6".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** [vp_frame1_frame] / [vp_frameS_frame], at [bsegs]: the frame with
    its spill slots written is again [vp_frame] (PGzvprintfWB's definitions are the ASan text's word for word). *)
Lemma vp_frame1_frame : forall (m : mem) a j0 j1 w16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra,
  rw_cells bsegs m a (vp_frame1 j0 j1 w16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  rw_cells bsegs m a (vp_frame j0 j1 (le8 w16) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra).
Proof.
  intros m a j0 j1 w16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra H.
  pose proof H as [[Hwf _] _]. unfold vp_frame1 in Hwf. cbn [cells_wf cell_wf] in Hwf.
  apply (rw_cells_recast m a _ _ H).
  - unfold vp_frame. cbn [cells_wf cell_wf]. repeat split; first [reflexivity | tauto].
  - reflexivity.
Qed.

Lemma vp_frameS_frame : forall (m : mem) a w0 w8 w16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra,
  rw_cells bsegs m a (vp_frameS w0 w8 w16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  rw_cells bsegs m a (vp_frame (le8 w0) (le8 w8) (le8 w16) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra).
Proof.
  intros m a w0 w8 w16 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra H.
  apply (rw_cells_recast m a _ _ H).
  - unfold vp_frame. cbn [cells_wf cell_wf]. repeat split; reflexivity.
  - reflexivity.
Qed.

(** 1.4: the head's pad0 bytes at offset 8 are again's (GzBW/PGzflushB's [pad0_len_le] / [pad0_again], whose
    proofs these are). *)
Lemma vp_pad0_len_le : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (pad0 : list byte),
  (length (pad0_14 g pad0) <= 16)%nat.
Proof.
  intros ptr DS IS g pad0. unfold pad0_14. rewrite !length_app, length_le4, length_firstn.
  destruct (g_mode g =? GZ_READ); [rewrite length_le4| rewrite length_firstn]; rewrite length_firstn; lia.
Qed.

Lemma vp_pad0_again : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (pad0 : list byte),
  length (firstn 4 (skipn 12 (pad0_14 g pad0))) = 4%nat ->
  firstn 4 (skipn 8 (pad0_14 g pad0)) = le4 (Z_to_bv 64 (g_again g)).
Proof.
  intros ptr DS IS g pad0 H0.
  assert (H : length (pad0_14 g pad0) = 16%nat).
  { pose proof (vp_pad0_len_le g pad0). rewrite length_firstn, length_skipn in H0. lia. }
  clear H0. unfold pad0_14 in *.
  set (A1 := firstn 4 pad0) in *.
  set (M := if g_mode g =? GZ_READ then le4 (Z_to_bv 64 (g_junk g)) else firstn 4 (skipn 4 pad0)) in *.
  set (R := firstn 4 (skipn 12 pad0)) in *.
  assert (LA : (length A1 <= 4)%nat) by (unfold A1; rewrite length_firstn; lia).
  assert (LM : (length M <= 4)%nat).
  { unfold M. destruct (g_mode g =? GZ_READ); [rewrite length_le4; lia| rewrite length_firstn; lia]. }
  assert (LR : (length R <= 4)%nat) by (unfold R; rewrite length_firstn; lia).
  rewrite !length_app, length_le4 in H.
  assert (LA' : length A1 = 4%nat) by lia.
  assert (LM' : length M = 4%nat) by lia.
  try rewrite <- !app_assoc. rewrite skipn_app, skipn_all2 by lia. rewrite LA'. cbn [app].
  change (8 - 4)%nat with 4%nat. rewrite skipn_app, skipn_all2 by lia. rewrite LM'. cbn [app].
  change (4 - 4)%nat with 0%nat. rewrite skipn_O.
  rewrite firstn_app, firstn_all2 by (rewrite length_le4; lia). rewrite length_le4.
  change (4 - 4)%nat with 0%nat. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

(** The model monad's bind is associative (1.4's gzvprintf binds gz_vacate, a model function the compiler inlines:
    its own gz_comp is then a call inside a bound action).  With functional extensionality the two trees are
    equal, so the refinement of one is the refinement of the other. *)
Lemma vp_bind_assoc : forall {N A B C : Type} (t : itree N A) (g : A -> itree N B) (f : B -> itree N C),
  ITree.bind N (ITree.bind N t g) f = ITree.bind N t (fun x => ITree.bind N (g x) f).
Proof.
  intros N A B C t g f. induction t as [r|n k IH|k IH]; cbn [ITree.bind].
  - reflexivity.
  - f_equal. apply functional_extensionality. intros x. apply IH.
  - f_equal. apply functional_extensionality. intros x. apply IH.
Qed.

Lemma vp_mbind_assoc : forall {St A B C : Type} (m : @M St A) (g : A -> @M St B) (f : B -> @M St C),
  mbind (mbind m g) f = mbind m (fun a => mbind (g a) f).
Proof.
  intros St A B C m g f. apply functional_extensionality. intros s. unfold mbind, ebind.
  rewrite vp_bind_assoc. apply f_equal. apply functional_extensionality. intros [|[a s']]; reflexivity.
Qed.

(** 1.4's last [gz_fields] clause for a write handle whose input lies at the start of [in]. *)
Lemma gv_f9 : forall {ptr DS IS : Type} (g2 : gzst ptr DS IS) (inp : Z), s_src (g_strm g2) = SrcIn 0 ->
  g_size g2 <> 0 -> 0 <= zlen (b_data (g_in g2)) ->
  g_mode g2 = GZ_WRITE ->
    (g_size g2 <> 0 ->
       match s_src (g_strm g2) with
       | SrcIn off => (inp = inp + off /\ 0 <= off <= zlen (b_data (g_in g2)))
                      \/ (inp = 0 /\ off = 0 /\ s_ain (g_strm g2) = 0)
       | SrcUser _ _ => True
       end)
    /\ (g_size g2 = 0 -> s_src (g_strm g2) = SrcIn 0 /\ s_ain (g_strm g2) = 0).
Proof.
  intros ptr DS IS g2 inp Es Hs Hz _. split; [| intros E; exfalso; exact (Hs E)]. intros _. rewrite Es. left.
  split; lia.
Qed.

(** The fields' C ranges do not read the input's source (GzBW/PGzwriteB's [zw_ok_src]). *)
Lemma gv_ok_src : forall {ptr DS IS : Type} (g : gzst ptr DS IS) v, gz_ok g -> gz_ok (set_src v g).
Proof. intros ptr DS IS g v H. unfold gz_ok in *. destruct g; cbn in *. exact H. Qed.

Section GzvprintfS.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api := (GzContracts.res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzvprintf's post at runtime state [Σ'] (the call's [gz_post] and [rt_after_f]). *)
Definition vp_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               c s m lo ERRNO_IV [] (fun r0 : option G * Z => owned (fst r0))
               (fun r0 s0' m0' a0' => res_api f GzPrintf.SN_TEXT_MAX file r0 s0' m0' a0' /\ sz_keep f (fst r0)
                                      /\ errno_cellA m0') r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** The epilogue at [VP_EP] (ra, s0..s11 back; the frame popped; the return; the result already in a0), at runtime
    state [Σ'] from memory [m2], whose frame cells are the entry's (the 1.3.1 text's [vp_exit]). *)
Lemma vp_exit : forall (f : option G) (file : Z) (r : option G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (j0 j1 j2 : list byte),
  env c s m (owned f) sp tp lo ->
  env c s2' m2 (owned (fst r)) (wz (bv_unsigned sp + -128)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (fst r)) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (fst r)))%nat ->
  frame c s s2' m m2 sp ERRNO_IV ->
  rw_cells bsegs m2 (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -128) ->
  res_api f GzPrintf.SN_TEXT_MAX file r s2' m2 (wz (snd r)) -> sz_keep f (fst r) -> errno_cellA m2 ->
  frm0 fc -> lo + 128 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (vp_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 x0 x1 (wz (snd r)) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6
             x7 x8 x9 x10 x11 t3 t4 t5 t6)
        F (wz VP_EP) fc None m2 (seg_rom bsegs)).
Proof.
  intros f file r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo r0 t0 t1 t2 x0 x1 a1 a2 a3 a4
         a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc j0 j1 j2 Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART
         Hmi Hstk HR HSZ Hec Hfc Hlo Hsp63.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs128 : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  unfold vp_frame in FR.
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 128) with 128 in Hsfr. replace (bv_unsigned sp + -128 + 128) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv2) as Kenv2. clear Henv2.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  unfold VP_EP.
  do 15 zstep.
  unfold keep in Ksfr, KR, Kenv2, KART, Kstk, Kec.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c s2' m2 _ sp _ tp lo s m _ Kenv2 Henv0); [rewrite Hs128; lia| rewrite Hs128; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr|]. split; [apply keeps_nil| split; [exact KR | split; [exact HSZ| exact Kec]]].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs m2 lo (bv_unsigned sp + -128) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** The model, the monad laws, the nodes and the credit terms. *)
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).

(** gzvprintf's world inside its frame, at runtime state [Σc], state [st], memory [mm] and handle [g1], from the
    entry's [Σ], [s], [m] and handle [g0] (GzBW/PGzputcOkB's GPI): the env at sp - 128, the client framed since the
    entry, the handle at the entry's state block, the runtime, the frame cells (the entry's ra and s0..s11), the
    runtime's frames / sp0 / vsh as at the entry, the live chunks kept, the handle's API invariant and its relation
    to the entry's with the slack [U],
    the fd open for writing, [sz_keep] and errno's cell.  [VPG P] has [P] in the API invariant's place: between
    [avail_in += len] and gz_vacate's return the pending input may reach into the second half of [in], so only
    [vp_wpart] holds there. *)
Definition vp_wpart (g : G) : Prop :=
  fresh_ok g /\ msg_ok g /\ out_ok g /\ src_ok g /\ src_in g /\ size_want g
  /\ (s_ain (g_strm g) <> 0 -> in_off g = 0).

Definition VPG (P : Prop) (U : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (sp tp : word) (g0 g1 : G)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
  env_A addr env cl_live cl_frames RT Σc c st mm (owned (Some g1)) (wz (bv_unsigned sp + -128)) tp lo
  /\ frame c s st m mm sp ERRNO_IV
  /\ gzf st mm (addr (g_self g0)) (Some g1)
  /\ ART RT Σc mm /\ mem_inv bsegs mm /\ stk bsegs mm lo (bv_unsigned sp + -128)
  /\ (exists j0 j1 j2, rw_cells bsegs mm (bv_unsigned sp + -128)
                         (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra))
  /\ rt_frames RT Σc = rt_frames RT Σ /\ rt_sp0 RT Σc = rt_sp0 RT Σ /\ rt_vsh RT Σc = rt_vsh RT Σ
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σc) (owned (Some g0)) (owned (Some g1))
  /\ P /\ g_mode g1 = g_mode g0 /\ g_mode g0 = GZ_WRITE /\ g_fd g1 = g_fd g0
  /\ gz_used g1 <= gz_used g0 + U /\ x_pos (g_x g0) <= x_pos (g_x g1)
  /\ wr_ok st (g_fd g1) /\ sz_keep (Some g0) (Some g1) /\ errno_cellA mm.

Definition VPI (U : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (sp tp : word) (g0 g1 : G)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
  VPG (api_ok (Some g1)) U Σ Σc c s st m mm lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.

(** The contract's post, at gzvprintf's credit [CP] with the refund. *)
Definition vp_Q (CP : Z) (Σ : rts RT) (c : Cl) (s : St) (m : mem) (lo : Z) (f0 : option G) (file : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : option G * Z -> St -> config -> Prop :=
  fun r s'' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (vp_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f0 file r s'') cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - CP + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)).

(** The finish: from the epilogue with the result [v] in a0 and the handle [g1], the contract's post. *)
Lemma vp_finish : forall (CP U v : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 g1 : G)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  mat_stable PMc ->
  env c s m (owned (Some g0)) sp tp lo ->
  VPI U Σ Σc c s st m mm lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  0 <= U <= GzPrintf.SN_TEXT_MAX -> - 2 ^ 63 <= v < 2 ^ 63 ->
  rt_credit RT Σ - CP + cr_backo C KC phi (Some g1) <= rt_credit RT Σc ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc -> lo + 128 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR r0 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 x0 x1 (wz v) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6
                 x7 x8 x9 x10 x11 t3 t4 t5 t6)
            F (wz VP_EP) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (mret (Some g1, v)) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP U v Σ Σc c s st m mm lo g0 g1 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc
         Hms Henv0 HW HU Hv CR LV Hfc Hlo Hsp63 HA.
  destruct HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & (j0 & j1 & j2 & FR1)
                  & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  apply (implMA_ret_evt RT AF nstep _ _ _ Σc PMc mo0 _
           (vp_post Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g0) (addr (g_self g0))
              (Some g1, v) st) cf Hms HA).
  - intros ms <-.
    apply (vp_exit (Some g0) (addr (g_self g0)) (Some g1, v) Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st
             m mm lo r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc j0 j1 j2
             Henv0 Henv1 Htp Hlive1 Hcl1 Hcf1 Hbd1 Hfr1 FR1 ART1 MI1 STK1); [| exact Hszk1| exact Hec1| exact Hfc| exact Hlo
                                                                           | exact Hsp63].
    cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact Hgzf1]|].
    split; [exact Hv|]. split; [| exact Hapi1].
    split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
    split; [exact Emd1|]. split; [exact Efd1|]. split; lia.
  - intros c' Hun. destruct (asta_unpin RT Σc PMc mo0 _ c' Hun) as [HA' _].
    exists Σc. split; [exact (asta_true RT Σc PMc _ c' HA')|]. split; [exact FRS1|].
    split; [cbn [fst]; exact CR|]. split; [exact SP1|]. split; [exact VS1|]. split; [exact LV| exact LK1].
Qed.

(** The owned blocks are 8-aligned (ASan's allocator gives 16; PGzgetcOkB's [Halign]). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).

(** The head's pad bytes of a handle at [A]: 16 and 4 of them, [again] at pad0's 8..12 (PGzflushB's lines). *)
Lemma vp_pads : forall (g : G) (m : mem) (A nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  rw_cells bsegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  length (pad0_14 g pad0) = 16%nat /\ length pad1 = 4%nat
  /\ firstn 4 (skipn 8 (pad0_14 g pad0)) = le4 (wz (g_again g)).
Proof.
  intros g m A nxt inp outp start skip how eof past rst pad0 pad1 Hhead.
  assert (Hpl : length (firstn 4 (skipn 12 (pad0_14 g pad0))) = 4%nat /\ length pad1 = 4%nat).
  { pose proof Hhead as Hh'. unfold head_cells, gz_head in Hh'. destruct Hh' as [[Hwf _] _].
    cbn [cells_wf cell_wf] in Hwf. clear - Hwf. tauto. }
  destruct Hpl as [Hpl LP1].
  split; [| split; [exact LP1| exact (vp_pad0_again g pad0 Hpl)]].
  pose proof (vp_pad0_len_le g pad0) as Hle. pose proof Hpl as Hpl'. rewrite length_firstn, length_skipn in Hpl'. lia.
Qed.

(** From gz_vacate's return (the flag false, a0 = 0; the text of [len] bytes added): the last error test, the
    epilogue, the contract's post. *)
Lemma vp_fin : forall (CP len : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 g5 : G)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  mat_stable PMc ->
  env c s m (owned (Some g0)) sp tp lo ->
  VPI len Σ Σc c s st m mm lo sp tp g0 g5 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  0 < len <= GzPrintf.SN_TEXT_MAX ->
  rt_credit RT Σ - CP + cr_backo C KC phi (Some g5) <= rt_credit RT Σc ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc -> lo + 128 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR (wz VP_RVA) (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz len) (wz (addr (g_self g0))) (wz 0)
                 a1 a2 a3 a4 a5 a6 a7 (wz (addr (g_self g0) + 16)) (wz ((addr (g_self g0) + 16) ≫ 3 + SHB))
                 (wz ((addr (g_self g0) + 144) ≫ 3 + SHB)) (wz ((addr (g_self g0) + 120) ≫ 3 + SHB)) x6
                 (wz (addr (g_self g0) + 48)) (wz (addr (g_self g0) + 120)) (wz SHB)
                 (wz ((addr (g_self g0) + 40) ≫ 3 + SHB)) (wz ((addr (g_self g0) + 136) ≫ 3 + SHB)) t3 t4 t5 t6)
            F (wz VP_RVA) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF
    (if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then gret gops (Some g5, g_err g5) else gret gops (Some g5, len))
    st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP len Σ Σc c s st m mm lo g0 g5 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 t3 t4 t5 t6 F fc
         Hms Henv0 HW Hlen CR LV Hfc Hlo Hsp63 HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & _
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hgzf1 as Hgc. destruct Hgc as [[Hfile Hrel] Hok]. cbn in Hfile.
  destruct (Hok g5 eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (INA : In (addr (g_self g0), 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as X. cbn [fst snd] in X.
    rewrite <- Hfile in X. exact X. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & _).
  pose proof (af_sp0_range RT AF Σc mm ART1) as SP0R.
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  rewrite <- Hfile in HA8.
  assert (HAh : addr (g_self g0) + 248 < 2 ^ 47) by (clear - HAe SP0R; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _).
  destruct (vp_pads g5 mm _ nxt inp outp start skip how eof past rst pad0 pad1 Hhead) as (LP0 & LP1 & HAG).
  destruct (negb (g_err g5 =? Z_OK) && (g_again g5 =? 0)) eqn:Eb.
  - (* an error and no EAGAIN pending: the handle's err *)
    apply andb_true_iff in Eb as [E1 E2]. apply negb_true_iff, Z.eqb_neq in E1. apply Z.eqb_eq in E2.
    rewrite E2 in HAG. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w12x RT AF (addr (g_self g0)));
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact LP0 | exact LP1
              | exact HAG | exact MI1 | exact E1 | (clear - Herr; unfold in_int in Herr; lia)]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (a1x & a2x & ->) & HA2). clear HA2x.
    eapply (vp_finish CP len (g_err g5) Σ Σc c s st m mm lo g0 g5 PMc mo0 c2); try eassumption.
    + unfold GzPrintf.SN_TEXT_MAX in *. lia.
    + clear - Herr. unfold in_int in Herr. lia.
  - (* no error, or an error with EAGAIN pending: len *)
    assert (HN : g_err g5 = 0 \/ g_again g5 <> 0).
    { apply andb_false_iff in Eb as [E|E].
      - left. apply negb_false_iff, Z.eqb_eq in E. exact E.
      - right. apply Z.eqb_neq in E. exact E. }
    rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w12l RT AF (addr (g_self g0)));
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact LP0 | exact LP1
              | exact HAG | exact MI1 | exact HN | (clear - Herr; unfold in_int in Herr; lia)
              | (clear - Hagain; unfold in_int in Hagain; lia)]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (a1x & a2x & ->) & HA2). clear HA2x.
    eapply (vp_finish CP len len Σ Σc c s st m mm lo g0 g5 PMc mo0 c2); try eassumption.
    + unfold GzPrintf.SN_TEXT_MAX in *. lia.
    + unfold GzPrintf.SN_TEXT_MAX in *. lia.
Qed.

(** gz_vacate (not a [gz_fn]: its stack budget [vac_stk] explicit) by its contract (projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAW/PGzprintfTailA.v). *)
Variable stack_of : gz_fn -> Z.
Hypothesis Hstk_rt : 128 + RT_STACK <= stack_of FGzvprintf.
(** B: gz_vacate's stack is GzVacateB form (its frame on top of gz_comp's need). *)
Hypothesis Hstk_vac : 128 + (ZB_GZ_VACATE_FRAME + stack_of FGz_comp) <= stack_of FGzvprintf.
Hypothesis Hfkc : (fk_of FGz_comp <= fk_of FGzvprintf)%nat.
Hypothesis HVAC : GzVacateB.gz_vacate_stmtA gops gfuel stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                    env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.

(** The model's last lines: the second vacate, the stalled-write arm, the last error test. *)
Definition vp_tail14 (g4 : G) (len : Z) : M St (option G * Z) :=
  gbind gops (gz_vacate gops gfuel g4)
    (fun x => let '(g5, vr5) := x in
       if (vr5 : bool) then
         let g6 := set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5) in
         gbind gops (if negb (g_again g6 =? 0) then gz_error gops g6 Z_BUF_ERROR (Some msg_stalled_printf)
                     else gret gops g6)
           (fun g7 => gret gops (Some g7, g_err g7))
       else if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then gret gops (Some g5, g_err g5)
       else gret gops (Some g5, len)).

(** From gz_vacate's entry (the text of [len] bytes added to the handle [g4]): gz_vacate by its contract (the flag
    comes back false), then [vp_fin]. *)
Lemma vp_vac : forall (CP len : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 g4 : G)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzvprintf <= FRAMES_MAX)%nat ->
  CP <= rt_credit RT Σ ->
  VPG (vp_wpart g4) len Σ Σc c s st m mm lo sp tp g0 g4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  0 < len <= GzPrintf.SN_TEXT_MAX ->
  g_size g4 <> 0 -> s_ain (g_strm g4) <> 0 -> s_ain (g_strm g4) < 2 ^ 31 -> gz_skp g4 = 0 ->
  rt_credit RT Σ - CP + cr_compN C KC phi g4 <= rt_credit RT Σc ->
  Z.of_nat (length (rt_live RT Σc)) <= LIVE_MAX ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR (wz VP_RVA) (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz len) (wz (addr (g_self g0)))
                 (wz (addr (g_self g0))) a1 a2 a3 a4 a5 a6 a7 (wz (addr (g_self g0) + 16))
                 (wz ((addr (g_self g0) + 16) ≫ 3 + SHB)) (wz ((addr (g_self g0) + 144) ≫ 3 + SHB))
                 (wz ((addr (g_self g0) + 120) ≫ 3 + SHB)) x6 (wz (addr (g_self g0) + 48)) (wz (addr (g_self g0) + 120))
                 (wz SHB) (wz ((addr (g_self g0) + 40) ≫ 3 + SHB)) (wz ((addr (g_self g0) + 136) ≫ 3 + SHB))
                 t3 t4 t5 t6)
            F (wz VP_VAC) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (vp_tail14 g4 len) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP len Σ Σc c s st m mm lo g0 g4 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 t3 t4 t5 t6 F fc
         Hfd Hms Henv HART Hcall Hlo Hsp Hceil Hfk Hcr HW Hlen Hsz Hain0 Hain31 Hskp CR LVM LV Hfc HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & (j0 & j1 & j2 & FR1)
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Henv as (Henv0 & _).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -128) mod 16 = 0).
  { replace (bv_unsigned sp + -128) with (bv_unsigned sp + (-8) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hmw4 : g_mode g4 = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct Hapi1 as (Hfresh4 & Hmsg4 & Hout4 & Hsrc4 & Hsin4 & Hszw4 & Hflat4).
  pose proof (HVAC g4 (addr (g_self g0)) Hmw4 Hfresh4 Hmsg4 Hout4 Hain31 Hsz Hsin4) as HV.
  unfold vp_tail14.
  rewrite gbind_mbind.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact HV.
  - exact (conj Henv1 (conj Htp (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))).
  - split; [split; [exact Hgzf1| reflexivity]|]. split; [exact Hwr1| exact Hec1].
  - constructor.
  - rewrite Esp. lia.
  - rewrite Esp. exact E16.
  - exact Hfc.
  - exact (pin_fdfs_only PMc mo0 Hfd).
  - exact (pin_mat_stable PMc mo0 Hms).
  - exact ART1.
  - split; [rewrite Esp; exact STK1|]. split; [rewrite SP1; exact Hsp0|].
    split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|]. rewrite Esp. exact E16.
  - rewrite Esp, (rt_ceil_vsh RT Σ Σc VS1). lia.
  - rewrite FRS1. lia.
  - clear - CR Hcr. lia.
  - change (Z.of_nat 0) with 0. clear - LVM. lia.
  - exact HA.
  - intros [g5 vr5] st5 cf5 (Σ5 & HAs5 & FRS5 & CR5 & SP5 & VS5 & LV5 & LK5). cbv beta iota.
    cbv beta in CR5. cbn [fst] in CR5.
    destruct (asta_eq RT Σ5 _ _ cf5 HAs5) as (ms5 & (Hpost & Haft) & HC5).
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF5 & fc5 & m5 &
                       -> & Hfc5 & (Henv5 & _ & Hlive5 & Hcl5 & Hcf5 & Hbd5) & Hfr5 & Hkp5 & HR5).
    destruct Haft as (ART5 & MI5 & STK5). rewrite Esp in STK5. cbn [ms_mem] in ART5, MI5, STK5.
    destruct HR5 as (((Ea0 & Hgzf5) & Hfresh5 & Hmsg5 & Hout5) & Evr & Hwb5 & Hused5 & Esz5 & Hxp5 & Hdir5 & Hsin5
                     & Hfit5 & Hcase5 & Hec5).
    cbn [fst snd] in *. subst vr5. cbv beta iota in Ea0. rewrite ?gzw_wz in Ea0. subst e0.
    replace (ret_pc (wz VP_RVA)) with (wz VP_RVA) in HC5 by (symmetry; apply ret_pc_even; unfold VP_RVA; lia).
    destruct Hwb5 as (Emd5 & Efd5 & Hsr5 & Hsi5 & Hsw5).
    assert (Hsr5' : src_ok g5 /\ room_ok g5).
    { destruct Hcase5 as [[Eg Hle]|[Ea Es]].
      - rewrite Eg. split; [exact Hsrc4| intros _ _; exact Hle].
      - split; [intros _; exists 0; exact Es| intros _ Hn; exfalso; exact (Hn Ea)]. }
    destruct Hsr5' as [Hsrc5 Hroom5].
    assert (Hmw5 : g_mode g5 = GZ_WRITE) by (rewrite Emd5; exact Hmw4).
    assert (Hapi5 : api_ok (Some g5)).
    { apply api_of_wA; [exact Hmw5| exact Hfresh5| exact Hmsg5| exact Hout5| exact Hsrc5| exact Hroom5| | exact (Hsi5 Hsin4)
                       | exact (Hsw5 Hszw4)].
      destruct Hcase5 as [[Eg _]|[Ea _]]; [rewrite Eg; exact Hflat4| intros Hn; exfalso; exact (Hn Ea)]. }
    assert (FR5 : rw_cells bsegs m5 (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
    { apply (rw_cells_agree_nw bsegs mm m5 _ _ FR1). intros y Hy. eapply Labove; [exact Hfr5| rewrite Esp; lia|].
      unfold ERRNO_IV. cbn [outside]. split; [|exact I]. unfold TP_A in *. lia. }
    assert (Hfr15 : frame c s st5 m m5 sp ERRNO_IV).
    { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr5 ltac:(rewrite Esp; lia)
                                            (fun y Hy => Hy))). }
    assert (Hskp5 : gz_skp g5 = 0).
    { unfold gz_used in Hused5. unfold gz_skp in Hskp |- *. lia. }
    assert (HW5 : VPI len Σ Σ5 c s st5 m m5 lo sp tp g0 g5 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
    { split; [exact (conj Henv5 (conj Htp (conj Hlive5 (conj Hcl5 (conj Hcf5 Hbd5)))))|].
      split; [exact Hfr15|]. split; [exact Hgzf5|]. split; [exact ART5|]. split; [exact MI5|]. split; [exact STK5|].
      split; [exists j0, j1, j2; exact FR5|].
      split; [rewrite FRS5; exact FRS1|]. split; [rewrite SP5; exact SP1|]. split; [rewrite VS5; exact VS1|].
      split; [exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK5)|].
      split; [exact Hapi5|]. split; [rewrite Emd5; exact Emd1|]. split; [exact Hmw0|].
      split; [rewrite Efd5; exact Efd1|]. split; [rewrite Hused5; exact Hu1|]. split; [rewrite Hxp5; exact Hx1|].
      split; [rewrite Efd5; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr5 Hwr1)|].
      split; [| exact Hec5].
      apply (sz_keep_trans _ _ _ Hszk1).
      apply sz_keep_of; [exact Emd5| intros _; exact Esz5| intros E; exfalso; exact (Hsz E)| lia]. }
    apply (vp_fin CP len Σ Σ5 c s st5 m m5 lo g0 g5 (fun _ => True) (cfg_model cf5) cf5 ra sp gp tp s0 s1 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 x6 v3 v4 v5 v6 FF5 fc5
             mat_stable_true Henv0 HW5 Hlen).
    + rewrite (cr_backo_write C KC phi g5 Hmw5). rewrite <- (cr_backN_skp0 C KC phi g5 Hskp5).
      clear - CR CR5. lia.
    + lia.
    + exact Hfc5.
    + lia.
    + exact Hsp63.
    + exact (asta_pin RT Σ5 _ _ cf5 HC5).
Qed.

(** GzWrite's [g2] (next_in pointed at [in] when nothing is pending), [nx] (where the text goes in [in]), and the
    handle after next[size - 1] = 0 (the first of gzvprintf's two NUL stores; next[0] = 0 is musl's vsnprintf's)
    (the 1.3.1 text's helpers). *)
Definition vp_g2 (g : G) : G := if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g.
Definition vp_nx (g : G) : Z := in_off (vp_g2 g) + s_ain (g_strm (vp_g2 g)).
Definition vp_g3 (g : G) : G :=
  set_inb (lset1 (b_data (g_in (vp_g2 g))) (vp_nx g + g_size (vp_g2 g) - 1) 0) (vp_g2 g).

(** A writing handle at the API (no caller buffer pending, its pending input from the start of [in]): [g2] is the
    handle pointed at [in], and the text goes right after the pending input. *)
Lemma vp_g2_eq : forall (g : G), src_ok g -> (s_ain (g_strm g) <> 0 -> in_off g = 0) ->
  vp_g2 g = set_src (SrcIn 0) g /\ vp_nx g = s_ain (g_strm g).
Proof.
  intros g Hs Ho. unfold vp_nx, vp_g2. destruct (Z.eqb_spec (s_ain (g_strm g)) 0) as [E|E].
  - split; [reflexivity|]. unfold in_off. cbn. lia.
  - destruct (Hs E) as [off Eo]. pose proof (Ho E) as Eoff. unfold in_off in Eoff. rewrite Eo in Eoff. cbn in Eoff.
    subst off. change (if false then set_src (SrcIn 0) g else g) with g.
    split; [| unfold in_off; rewrite Eo; lia].
    clear - Eo. destruct g. repeat match goal with st : gzstrm _ _ |- _ => destruct st end.
    cbn in Eo. subst. reflexivity.
Qed.

Lemma vp_g3_eq : forall (g : G), src_ok g -> (s_ain (g_strm g) <> 0 -> in_off g = 0) ->
  vp_g3 g = set_inb (lset1 (b_data (g_in g)) (s_ain (g_strm g) + g_size g - 1) 0) (set_src (SrcIn 0) g).
Proof. intros g Hs Ho. destruct (vp_g2_eq g Hs Ho) as [E1 E2]. unfold vp_g3. rewrite E2, E1. reflexivity. Qed.

(** [owned_set_inb_c3], [gz_ok_set_inb_c3] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC3/PGzVprintf.v. *)
Lemma vp_owned_inb : forall (g : G) l, zlen l = zlen (b_data (g_in g)) -> owned (Some (set_inb l g)) = owned (Some g).
Proof. intros g l E. unfold GzContracts.owned, gz_allocs, gz_owned, buf_allocs, set_inb, set_in. cbn. rewrite E. reflexivity. Qed.

Lemma vp_ok_inb : forall (g : G) l, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> gz_ok (set_inb l g).
Proof. intros g l H E. unfold gz_ok in *. unfold set_inb, set_in. cbn. rewrite E. exact H. Qed.

(** GzBW/PGzzeroB's [u8arr_appA], [lput_lenA] (copied: this file does not need PGzzeroB's cone). *)
Lemma vp_u8arr_app : forall (m : mem) a l1 l2,
  u8arr bsegs m a (l1 ++ l2) <-> u8arr bsegs m a l1 /\ u8arr bsegs m (a + Z.of_nat (length l1)) l2.
Proof.
  intros m a l1 l2. unfold u8arr. rewrite bytes_at_app, length_app, Nat2Z.inj_add. split.
  - intros [[B1 B2] (Ha & Hl & W)]. split; split; try assumption.
    + split; [lia|]. split; [lia|]. intros i Hi. apply W. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (a + Z.of_nat (length l1) + i) with (a + (Z.of_nat (length l1) + i)) by lia. apply W. lia.
  - intros [[B1 (Ha & Hl & W1)] [B2 (Ha2 & Hl2 & W2)]]. split; [split; assumption|].
    split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_le_dec i (Z.of_nat (length l1))) as [Hlt|Hge].
    + apply W1. lia.
    + replace (a + i) with (a + Z.of_nat (length l1) + (i - Z.of_nat (length l1))) by lia. apply W2. lia.
Qed.

Lemma vp_lput_len : forall l off bs, 0 <= off -> off + zlen bs <= zlen l -> zlen (lput l off bs) = zlen l.
Proof. intros l off bs H1 H2. unfold lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

(** A one-byte cell as a byte array and back ([u8arr_of_C1_c3] / [rw_C1_of_u8arr_c3] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC3/PGzVprintf.v). *)
Lemma vp_u8arr_of_C1 : forall (m : mem) A b, rw_cells bsegs m A [C1 b] -> u8arr bsegs m A [b].
Proof.
  intros m A b [[W B] R]. split.
  - cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  - cbn [cells_size csize Nat.add] in R. exact R.
Qed.

Lemma vp_C1_of_u8arr : forall (m : mem) A b, u8arr bsegs m A [b] -> rw_cells bsegs m A [C1 b].
Proof.
  intros m A b [B R]. split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize Nat.add]. exact R.
Qed.

Lemma vp_skipn_nth : forall (l : list Z) n, (n < length l)%nat -> skipn n l = nth n l 0 :: skipn (S n) l.
Proof. induction l as [|x l IH]; intros [|n] Hn; cbn in Hn |- *; try lia; [reflexivity|]. apply IH. lia. Qed.

(** [in] around its byte [k]: the bytes before it, the byte (as a cell, for a store), the bytes after it. *)
Lemma vp_inb_split : forall (m : mem) A (l : list Z) k, 0 <= k < zlen l ->
  u8arr bsegs m A (gz_bytes l) ->
  u8arr bsegs m A (gz_bytes (firstn (Z.to_nat k) l)) /\ rw_cells bsegs m (A + k) [C1 (Z_to_bv 8 (lget l k))]
  /\ u8arr bsegs m (A + k + 1) (gz_bytes (skipn (Z.to_nat (k + 1)) l)).
Proof.
  intros m A l k Hk H. unfold zlen in Hk.
  rewrite <- (firstn_skipn (Z.to_nat k) l) in H.
  rewrite (vp_skipn_nth l (Z.to_nat k)) in H by lia.
  unfold gz_bytes in H |- *. rewrite map_app in H. apply vp_u8arr_app in H. destruct H as [H1 H2].
  rewrite length_map, length_firstn in H2.
  replace (A + Z.of_nat (Init.Nat.min (Z.to_nat k) (length l))) with (A + k) in H2 by lia.
  change (map (Z_to_bv 8) (nth (Z.to_nat k) l 0 :: skipn (S (Z.to_nat k)) l))
    with ([Z_to_bv 8 (nth (Z.to_nat k) l 0)] ++ map (Z_to_bv 8) (skipn (S (Z.to_nat k)) l)) in H2.
  apply vp_u8arr_app in H2. destruct H2 as [H2 H3]. cbn [length] in H3. change (Z.of_nat 1) with 1 in H3.
  split; [exact H1|]. split; [exact (vp_C1_of_u8arr _ _ _ H2)|].
  replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia. exact H3.
Qed.

(** ... and back, the byte cleared: [lset1 l k 0]. *)
Lemma vp_inb_join : forall (m : mem) A (l : list Z) k, 0 <= k < zlen l ->
  u8arr bsegs m A (gz_bytes (firstn (Z.to_nat k) l)) -> rw_cells bsegs m (A + k) [C1 (Z_to_bv 8 0)] ->
  u8arr bsegs m (A + k + 1) (gz_bytes (skipn (Z.to_nat (k + 1)) l)) ->
  u8arr bsegs m A (gz_bytes (lset1 l k 0)).
Proof.
  intros m A l k Hk H1 H2 H3. unfold zlen in Hk. unfold lset1, lput. cbn [length].
  replace (Z.to_nat k + 1)%nat with (Z.to_nat (k + 1)) by lia.
  unfold gz_bytes in *. rewrite !map_app. apply (proj2 (vp_u8arr_app _ _ _ _)). split; [exact H1|].
  rewrite length_map, length_firstn.
  replace (A + Z.of_nat (Init.Nat.min (Z.to_nat k) (length l))) with (A + k) by lia.
  apply (proj2 (vp_u8arr_app _ _ _ _)). split; [exact (vp_u8arr_of_C1 _ _ _ H2)|].
  cbn [map length]. change (Z.of_nat 1) with 1. exact H3.
Qed.

(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    as GzBW/PGzputcOkB). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.
Hypotheses (HC : 0 <= C) (HKC : 0 <= KC) (Hphi : forall d, 0 <= phi d).

Lemma vp_errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree_nw bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

(** A point of a range that misses every interval of [W] is outside [W]. *)
Lemma vp_outside_sep : forall (W : list (Z * Z)) E n x, Forall (fun iv => E + n <= fst iv \/ snd iv <= E) W ->
  E <= x < E + n -> outside W x.
Proof.
  induction W as [|[a b] W IH]; intros E n x HF Hx; [exact I|].
  pose proof (Forall_inv HF) as H1. pose proof (Forall_inv_tail HF) as H2. cbn [fst snd] in H1.
  cbn [outside]. split; [lia| exact (IH E n x H2 Hx)].
Qed.

(** A store inside gzvprintf's frame, the free stack below it or the owned blocks keeps the env at sp - 128 and
    the client's frame since the entry (the env goes up to the entry's sp by [law_pop] and down again by
    [law_push]). *)
Lemma vp_keep : forall (c : Cl) (s st : St) (m mm mm' : mem) (lo : Z) (sp tp : word) (O0 O : list (ptr * Z)),
  env c s m O0 sp tp lo -> env c st mm O (wz (bv_unsigned sp + -128)) tp lo -> frame c s st m mm sp ERRNO_IV ->
  stk bsegs mm (bv_unsigned sp + -128) (bv_unsigned sp) ->
  lo + 128 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  munch ((lo, bv_unsigned sp) :: fp_of addr O) mm mm' -> wmono bsegs mm mm' -> mem_inv bsegs mm' ->
  env c st mm' O (wz (bv_unsigned sp + -128)) tp lo /\ frame c s st m mm' sp ERRNO_IV.
Proof.
  intros c s st m mm mm' lo sp tp O0 O Henv0 Henv1 Hfr1 Hs Hlo Hsp63 MU WM MI.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  pose proof (Lpop c st mm O sp (wz (bv_unsigned sp + -128)) tp lo s m O0 Henv1 Henv0 ltac:(rewrite Esp; lia)
                ltac:(rewrite Esp; exact Hs)) as HenvU.
  split.
  - exact (Lpush c st mm mm' O sp (wz (bv_unsigned sp + -128)) tp lo HenvU ltac:(rewrite Esp; lia) MU WM MI).
  - destruct (Lown c st mm mm' O sp tp lo HenvU MU WM MI) as [_ Hfr].
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono c st st mm mm' sp sp [] ERRNO_IV Hfr (Z.le_refl _) (fun _ _ => I))).
Qed.

(** The invariant after such a store, with the handle [g1'] it leaves at the state block (the same blocks owned). *)
Lemma vp_step : forall (P P' : Prop) (U U' : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm mm' : mem) (lo : Z)
    (sp tp : word) (g0 g1 g1' : G) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j0 j1 j2 : list byte),
  env c s m (owned (Some g0)) sp tp lo ->
  VPG P U Σ Σc c s st m mm lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  lo + 128 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> TP_A < lo ->
  munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g1))) mm mm' -> wmono bsegs mm mm' -> mem_inv bsegs mm' ->
  ART RT Σc mm' ->
  rw_cells bsegs mm' (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  owned (Some g1') = owned (Some g1) ->
  gzf st mm' (addr (g_self g0)) (Some g1') -> P' ->
  g_mode g1' = g_mode g1 -> g_fd g1' = g_fd g1 ->
  gz_used g1' <= gz_used g0 + U' -> x_pos (g_x g0) <= x_pos (g_x g1') -> sz_keep (Some g0) (Some g1') ->
  VPG P' U' Σ Σc c s st m mm' lo sp tp g0 g1' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Proof.
  intros P P' U U' Σ Σc c s st m mm mm' lo sp tp g0 g1 g1' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j1 j2
         Henv0 HW Hlo Hsp63 HTP MU WM MI' ART' FR' EO Hgzf' Hapi' Emd' Efd' Hu' Hx' Hszk'.
  destruct HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & (k0 & k1 & k2 & FR1)
                  & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  unfold vp_frame in FR1.
  pose proof (stk_of_rw_cells bsegs _ _ _ FR1) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 128) with 128 in Hsfr. replace (bv_unsigned sp + -128 + 128) with (bv_unsigned sp) in Hsfr by lia.
  destruct (vp_keep c s st m mm mm' lo sp tp (owned (Some g0)) (owned (Some g1)) Henv0 Henv1 Hfr1 Hsfr Hlo Hsp63 MU WM
              MI') as [Henv' Hfr'].
  pose proof (Lstk _ _ _ _ _ _ _ Henv') as STK'. rewrite Esp in STK'.
  assert (Hec' : errno_cellA mm').
  { destruct Hec1 as [v Hv]. exists v. apply (rw_cells_agree_nw bsegs mm mm' _ _ Hv). intros x Hx.
    cbn [cells_size csize Nat.add Z.of_nat] in Hx. apply MU. cbn [outside]. split; [lia|].
    apply (vp_outside_sep _ (TP_A - 164) 4 (bv_unsigned x)
             (Lcsep c st mm (owned (Some g1)) (wz (bv_unsigned sp + -128)) tp lo (TP_A - 164) 4 Henv1
                (Hcl_errno c st _))). lia. }
  unfold VPG. rewrite EO.
  split; [exact (conj Henv' (conj Htp (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1)))))|].
  split; [exact Hfr'|]. split; [exact Hgzf'|]. split; [exact ART'|]. split; [exact MI'|]. split; [exact STK'|].
  split; [exists j0, j1, j2; exact FR'|].
  split; [exact FRS1|]. split; [exact SP1|]. split; [exact VS1|]. split; [exact LK1|].
  split; [exact Hapi'|]. split; [rewrite Emd'; exact Emd1|]. split; [exact Hmw0|].
  split; [rewrite Efd'; exact Efd1|]. split; [exact Hu'|]. split; [exact Hx'|].
  split; [rewrite Efd'; exact Hwr1|]. split; [exact Hszk'| exact Hec'].
Qed.

(** The shadow byte of an address in a live chunk: 0, or a partial granule covering it. *)
Lemma vp_shadow : forall (Σ : rts RT) (m : mem) (Bi N Ab : Z), ART RT Σ m -> In (Bi, N) (rt_live RT Σ) ->
  Bi <= Ab < Bi + N -> 0 <= Ab -> exists b : byte, bytes_at bsegs m (Ab ≫ 3 + SHB) [b] /\ sh_ok b Ab.
Proof.
  intros Σ m Bi N Ab HA IN Hr H0.
  destruct (proj2 (af_acc_live RT AF Σ m Bi N HA IN) (Ab - Bi) ltac:(lia)) as (b & HB & SB).
  replace (Bi + (Ab - Bi)) with Ab in HB, SB by lia.
  exists b. split; [| exact SB]. unfold shad in HB.
  replace (Ab ≫ 3) with (Ab / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity). exact HB.
Qed.

(** GzBW/PGzwriteB's [zw_ok_cp]. *)
Lemma vp_ok_cp : forall (g : G) l a p, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> 0 <= a < 2 ^ 32 ->
  - POS_MAX <= p <= POS_MAX -> gz_ok (set_pos p (set_ain a (set_inb l g))).
Proof. ltac2:(KReplay.run1z (kr_t_PGzvprintfB ()) [] "#1s[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10p,3ptrp,2DSp,2ISO3g001CS11g001cS12O1Q12Q12g002AS13!sX3f3O4g003XS14!sM%42S15Q12f3O2Q!s0$g005CS16!sb%g006VS17!sp44O4O2O2!tR$7gS18g008BS19g008^S1:f3O2g009<S1;f3g009XS1<g00:5S1=g00:SS1>g00;8S1?O1O1S1@Q1=Q1>!s%1!sB$O1S1A!s,%BO1S1CO2S1DO2O2Q18Q!tD$;]S1Eg00<:S1FO1!uH%9f3Q1F!sN%!v_4!sa$8Q19Q1:g00=SS1Gg00>fS1H!ug40O4S1IO1S1JO2Q1;Q1JQ1<Q!u&$g00@6S1KQ!s%,!u+&O1S1LO1O2S1M!t|+!tA,@[S1NQ!s}%O!t~$Q1Og00AnS1PQ1@g00BKS1Q!t\9RO2S1S!s}2EQ1FO1g00C^S1T!t&&U!t&&U!v'+8g00E0S1Vg00FHS1W!t19XO1!t#$Vg00G[S1Y!sM7!sJ&!uM&Q1R!v?&RQ!uk4=Q1AO1S1Zg00HlS1[!tE9\!t~&\!y#7!s%/KQ1LO1S1]!w5'!s$/S1^!tM+Vg00J?S1_!u7>Vg00KTS1`!u[Eg00LfS1a!u59b!uw&b!y8+Q!tp$2S1c!t`0N:S1d!t`BOLS1e!sJBP_S1f!sJBR3S1g!sJBSJS1h!utHT^S1i!ut9j!ut&jQ!ud-!#3v%V1S1k!s]7g00WDS1l!sM%WdS1m!sh$:O2!yj$=!|a$n010!s#$20000O3!u/+XAS1n!u/HYSS1o!sJ,g00ZeS1p!uA9qO3S1r!uF&rQ!#3x,!sw,\8S1s!s_,Q!s[%t!{$&tQ!}X1!s^,]KS1u!s^4v!t;&v!t;&g00^^S1w!v`%Q1Xg00_7S1xO3O1!sr$!sj0!u>51O4O3Q1P!zF$Q!sE7S1yO2O2pB1000!tx&!t>+RQ1:!t9%!s6%5!s+$!#8l%Q!#8g51!#8g$S1z!tC$l!sV$mQ!#3g51O4Q1xO2S1{!xN'Q1@!xQ1Q!tj$3!tj%!#4d$`KS1|!wu7!tq8g00a_S1}!tv;!ts-{!}a'!z#4!tT6c1S1~!#<\$!vO$;Q1:f!v\$;f0!#4d0B!#4@'2O2i201cpB0120S20g00cRS21!vm'1Q12O1g00coS22!{683S23!{_&;!ub&23O2Q1CO2!{r%eBS24!{r9O2!s$S!vs/f8O2Q1z!tL&!#8='GQ!#;u4g00fVS25!tU47g00gjS26!s@48g00i>S2!yi59f2O5O5O5S28O4S29O1S2!~w$;Q2:!#9[4:Q1NQ!sL%;!}=%2;!{h<Q!sz%<O2S2=O!#<:6Q1T!st&>!st&>!#<5+Q1V!{B6!s{&?!#6Y&Q!#<#4!sI$!#<$12<!uK&<!uK5ZQ!#;s4!t5&@!te&@Q!#;7-Q!#;24!tB/VQ!#;-4!tb7!#;&4!tD&A!tz&A!#85-VQ!#:n4!tD2e!sFBf!sFBg!sFBh!uLHi!uL:B!uL&B!#:[2Q!#:V4!sY$!#59+2B!#:MHQ!#:H4!tq8!#:D,!#8#5!t~&CO3S2D!u'&D!#:@5Q!#:;/!sV%E!yG&EQ!{Y1!sY+u!sY4F!t1&F!t1+!#8q&2?Q!#:+KQ!~p68Q!~k69Q!~f6:f3!~f'G!#:t?Q2GO4S2HO!#:u:2<!#:uQ!sx$O!#8~0!#:s6!sN$!#:t$2I!#:t<!ti$!#9F+Q!#:o4!yr&!tl8}!tlF2I!#:l<!tL4~!sX$0Q!#:#2Q!#9z4!zh%3S2J!#9{2JO!#9{'Q!#9v4!{H&O2!s$Si212HlpB1121i221H!s1$2f!wi&g00jR!#<v$g00kd!u71O2S2K!sD+lDS2L!sG%O1Q!s1-!#=]%!s%Bg00mXQ2KO1g00n:!uR,!}#3!#;W9oOS2M!{;4GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKS2NO4S2OO1S2P!}L&P!#;K:!sL$Q!~M&Q!|?>!sz$RO2S2!#P_8Q1T!st&T!st&T!#;KD!s{$U!#;K?N!#;K4!#PM%2R!#;KJ!t5$V!te&V!#;KDN!#;KAN!#;KG!tD$W!tz&W!#;KDN!#;KAN!#;KAN!#;KAN!#;KAN!#;KG!uL$X!uL&X!#;KGN!#;K/X!#;K]N!#;KT!t~$YO3S2Z!u'&Z!#;KD!sV$[!yG&[Q2!#N`6!#;K1!sY$\!t1&\!#;K4U!#;KN!~d5H!~fQOKS2]!#;IA]O4S2!{q$!#;I8!#O@R!sx$O2O2S2_!#;LC]!#;L'`!#;L=^!#;LDN!#;LN]!#;L3`!#;L=^!#;L^N!#;L$a!#;L2aO!#;L@NO!#NEdgO2Q2_O3g010b!v95fBO!wl$!sA%!#:7/fIO1!{&%!s2%!#9,8!sL'9!s2&!y{%fEO2S2!~n$S2d!sY-!#8o$!td$19fg!#8e-!sG+MO1S2efH!tK$fH!tF$S2fO2S2g!sP,2efG!sH%G!th&S2h!tk/!tR%iQ1;fE!sj&jO2S2k!sK-ZfD!tX%D!#8X%S2l!t10!#L#$fA!t1+m!sE0?!sE%?!sE+n!tP0=!sE%=!#5q%S2o!sd0!#O$$f!#O#&S2p!sE0;!sE%;!sE+q!sE0!#R3$f!#R2&S2r!sE09!sE%9!sE+s!sE08!sE%8!sE+t!u007!sE%7!u0+u!sB$4Q12f6!~,+f7!#7gBS2v!tE05!s~%5!tE+w!tE0hO2S2xQ1;fh!#7@Bf3O3S2y!x,$Q2yQ!z+'z!sX'!s[+u!s[3{!tS$Q2{!#7A2fH!#7@9f!}w$|!{C&FO2S2}!#6&+S2~!t=$!sl'E!#6+%S30!s8&1!#5[-fI!#5E$31!#5E;!t1$3!#5GC!#M74g!#M76h!#M76i!#9Q6JfI!#9UNOKS3!#M}&34!#6|9fC!w_$35!uz,31!#6i;fFO2O3S36!#6kEfFO3S37!#6U13!zz$C!yQ&!z4$>!z4%>!z4'38!s,%9O2!s$Oi231zpB0123g011@S3:!y}-GfH!#6/,H!#6/'S3;!zN1N!sO'9!s2&!ym&DO2S3<!sY%=!sY-!#G{'!s^-!s2$!#6<,!#5Q-2ef!#T0$fF!#5N$3>O2S3?!tT/!t;%@Q1;fD!sK&AO2S3B!sK-Zf!vc$9fC!#5s&3C!t40@!t4%@!u_+DQ18Q3!}50!#5;,!}W%3E!t~$q!s+$r!s+$s!s+$t!t&0!#4/+!t&&F!s|06!sE%6!s|+G!sB$!|{$5!|x,6!#4NC3H!tE04!s~%4!tE+I!tE/!#E9/f!zf$!#x/%3J!#4^C!sU$K!x-%3KQ!xX'L!sX'!#4^7!s[$M!t2&M!#4^3G!#4^,2{Q2c!#4C,3N!sz$!sQ'D!#4C'O!}]&!}H/1m!#5R$2S3P!#4D<EO2S3Q!#4D&S3R!t0$!#4G5!#3`4!#3^Of2OKS3S!#3W'2b!#3B,P!#3B<E!#3B$T!#3BFEO3S3UO3S3V!sO$!#3E'UO!#3E$S3W!y-,!#=`+!y-&X!s,%YO2!s$MQ18Q!~k%!~>6ff!|{%f!~4&S3ZQ!~7+!}s%!}T%!};%!|z/!|aA!|H%!|/%!{T%!{;1fgO2S3[Q1;fg!yw&S3\!sN$!zZ$!y^%!xZ=!#9{4f!#9{6g!#9{6hQ3S!#96&]O4S3^Q!x+'S3_Q!v}QO2!v|&!#EH5Q1T!#F$,!s2$!#6<-gQ!w1+!#DN$!#D5$!#Ct$!#C[$!#CB$!#C%$!w1;!#A\$!#A%$!#@h0!#3@03O3S3`!~4&`!#3@,!#@L$!#?5$!#>{&!#<=2!wh&aQ!#>^C33O4Q!#<8'!#;4PQ3:!y5&iO2S3bQ1;fi!tx$S3c!uP1GfJ!#;?,J!#JH;J!#;<,JO1Q2}O!#Ir3FO1fh!{o%h!#J;32efI!}>%I!}>+!xY$!#J6-1:!#As$eQ3>!t+0Zf!#iA$fE!#[<-!t#'!#l:$fB!t#+fQ!|t+!t#+!#?-+!#9l%!tF$3XQ!y0>!sc+!#H@+!#Xv0f7!#7&+8!#X_G!u&'!#;K+!w6/3bQ3cO!#:#=4O3S3!w'%Q3h!wM2!sX'2|!t'$Q2|!#9k3I!#GK:5!#Vb&fGO!#VI9fF!#VH>fE!t8%!#:4,J!#:4%i!#:4<GO!#GOUh!#4R6i!#4R6j!#:m6K!#GQPOK!#5<$!#:p'3a!#:p,i!#:p<G!#VvIfGO3S3j!#G12jO!#G1%2nO2!s$SQ!~T%j!xo$!~n'!}Z&jO2S3kQ19fj!}]$S3l!z/1GfL!~s-L!~s<L!~s-L!#G1'HO2S3m!sV-3kQ3lO!}i1K!{e%K!}i+n!sE0!#Bx$fJ!#F]%oO2S3!#Sg,1:!t4%qQ2f!te0Z!#VV$9fG!#3-6!v%$AO2S3!~B$!#3,$!sx+!#G8+!#3#%!#8k$!tg$!#=B%!#333!sc+!#U#+!#3#19!{u,:!#3#F!#Tz1kO2S3tQ1;fk!#E{C6O3S3u!wX%3uQ!wJ0!sX,u!sX3!$3P%3v!#333K!#33:7!#33'IO!#33:H!#33?GO!#332L!#33%w!#33<I!#33Vj!#336k!#336l!#336MfL!#37N!#333!un2F!un13w!#3E<I!#3EJIO3S3x!#3E2xO!#3E&mO2!s$SQ!~~%k!~~$!#?5'Q1GfNO1O2S3y!~{&N!~{&S3!#ZZ&3yQ3z!ze3N!s^%!#32%N!#32'JO2S3{O!{=1!#4U%l!sV$fl!#?16!#Ml$fM!tJ&|O2S3}!sH0L!sH%L!sH&~O2S40!tc/!tJ$41Q3o!tK0Z!#@5$9fI!#3H,!#I9%r!sf0!#?\+!#36$4!sQ$!#EM$!#?b$!#3B4!#Id$!|/%;!{b,<!~xH!tM1m!tM%m!~uD8O3S4!$LS$Q43Q!w51!~u8!sX$!#ST$Q44!~u4M!~u;9!~u+KO!~u;J!~u@IO!~u3N!~u%45!~u=K!~uWl!~u7m!~u7n!~u7OfN!~yO!~uCH!un145!~u=K!~uKKO3S46!~u246O!#_G2!s3$;fC!#<y&47O2!s$SQ!~o+O!~o&Q!#_F/NfP!~^-P!~^+LO2S4!#`_$49!zO-!#O_+!s^,!s2$!~k7O!u7%O!u7+:!sE0N!sE%N!~h%4;O2S4<!{c/!tT%=Q!#3'$>!sA-Z!#@6$9fK!#_+&4!~h$!#Kz$!#_|'!#_r'!~g&@Q18Q47Q!#?J'!~s6!#Ld$!{y$=!{T,>!#^2C4AQ!#?j'!v~,!#QW-:O3S4!$:=%4B!~}D!sU$!#ac$Q4CQ!wT'!#MS'!#3$7!s[$E!t2&E!#3$3O!#3$:;O3S4F!xk&!wU$G!#^4,4!#`^$!sl'L!#31?K!tv%I!#34/P!#34%J!#34<M!|N,S4K!t?$!#^CGQfP!~TOOKS4L!~M;JO!~M1J!~M=!t}$S4M!~PGMO3S4N!~P3N!~P4EO2Q2jO2S4O!vc%PO2!s$K!y&1G!}V';!s2&!#JH,!~/6fn!|]%n!}}-!}d%!}H%!}3%!|r5!|`M!|,7foO2S4QQ1;fo!{u-!{I%!z2%!xw=5!#8^6!#904o!#906pQ4L!#8F'!x1+!w4OO2O2Q!#5p9Q!#5p,Q!#5p8!$8E$f!$8D$S4RO2S4SQ!w;+!v?+!sD$TQ3|!xN0Z!#A{$9fL!#AA-!#ZS$!#nq&!#}:'!#Le'!#A\$!wr;!tA+!#|l+!#MG1>!~+,?!#AMF!#B7$1!#5a7;O3S4U!z^%4U!#5aC!sU$!$8n%4VQ4G!sU/!sX'4!$F`%4!$F`3!#4+$!#5M6<O3S4W!#5M%NO2S4X!#AU9M!#5J?LO!}e$Y!#5J/Q!#5J%Z!#5J<N!#AXD!#5G4R!#5IPOK!#5D'!#7;-4Z!#52<N!#@YJNO3S4[!#5/2[O!#5/%3?O2!s$O!#L?,NfRO1O2S4\!s8$!s5$Q4XO2S4]!y?1G!sP%!#5A%RO!#Xc14\Q4]!ys0!#5I%p!yf$fp!}V7Q!{k%Q!}V&^O2S4_!st$!$n2/!yI%`Q4;!t/0Z!#Lu$9fM!}V/!#WD$!#e'&3eQ!#yB$!#@%%a!t+$OQ!}_?!#d%$!zM$?!y},@!}CH!|:0fq!uV%q!}0D!|/$b!uD$Q4b!wG$O!}05!$A{%4W!}04Q!}0;=!#KY'OO2S4c!},:N!},@!xV&!}&-R!}&&d!}&=O!#K\Vp!#9R6q!#9R6r!}i7!}kR!#K\3!#3`-4d!}o=O!}oKOO3S4e!}o3eO!#WA&hO2!s$SQ!}a+SO1Q4c!#K1/!#;d+T!#;d,T!#;d'S4!#a&,2efS!z_%S!#JY'!$9[0!$K$$f!$K#$S4hO2S4i!{H0PO2S4jQ!#<I$!$9T0!$wN$fO!#JY'lQ18Q!#W'$!#cS'3qQ!$;-$!}V&!#tc$!#y-,!}b54!#;s,A!zQ,!$\CCS4!#A^$!#<v/!#;v0>O3S4o!|t&o!}lD!sU$!#56$Q4p!|v&!v0$q!uD%!#WX'!se+u!se3s!t<&s!~24S!~2;?O3S4t!t=&QO2S4u!#Jc-!$9k$!#=&,!~8>!#F~%w!~;0T!~;&x!~;=Q!#Jc-y!t?$!#<BGUfT!}[OOKS4z!#Jc:NO!#4D/4x!}f=!t}$S4{!}iGQO3S4|!}i3|!}i'3d!vQ%}O2!s$I!xn1G!}O';!s2&!#mq9!}u,!s2$Q!yh%!sL-!#<L%r!|s%r!#Jo-!#J#$!}^$!}I%!}05!|vM!|C7fsO2S4~Q1;fs!#Jo-!sc%!z>$!y'=5!#7q6!#8C4s!#8C6tQ4z!#Jo+!x='!wRM!s$%Q!#5[1T!wV$fT!#5<$50O2S51Q!vh+!ul+QO2S52Q4^!wO0Z!#K+$9fP!#?l-}!s+$!$G80!#~>+!#Ii'!$'C-!wN5!s`+!#]9+!#JK1B!}l,C!#drG!$I9,!#5S2?O3S53!zZ%53!#5SC!sU$4!zc%54Q4u!sU/!sX'4t!sv%4t!#553T!#55:@O3S5!$7E$@fRO2S56!#@D9Q!#52?PO2O2S57!#52/U!#52$58!#52<R!#JKVV!#51P!#JK-!#6{,58!#4r<R!#?ZJRO3S59!#4o159O!#4o&pO2!s$M!#|%0Q1TfVO1O2S5!s=%!s5$!#p3$!y?0G!sM%!#5=%V!#5=;V!#5=,VO1Q56O!#5=7!%+T$ft!#Jc6!#R>$fU!}u&;O2S5<Q18Q5!$^a/!ya%=Q4h!t/0Z!#KK$9fQ!}u-!#Z+%!#p>&41Q!#|{$!#@3$5>Q1!#U_'!}w:!#ZP$!ze%C!z=,D!#JcG!#}-0u!uV%u!}HD!|G$?!vn%5?!vj2!sX'5!$Q<$Q55!}H4!$`%:fA!#Jc'SO!#o>:!$^d?fQ!t8%!}?-V!}?&@!}?=S!#J`Vt!#9C6u!#9C6v!}~7W!~$Q!#J`3!#3u-5@!~+=S!~+KSO3S5A!~+3AO!~+'!$/BV!}s+W!}s'!#J`'2ef!#Pt$fW!#J2&5!$M-,2efV!sE%V!|}&CO2S5!#>\0TO2S5EQ!#<7$!$L%-Z!#K6$9fS!#J2&5GQ1!#UD&!#nS'4=Q!#zX$!|}&!$C>$!#?n$pQ!}18!#U-$!zH%E!y{,F!#J2C5IQ!#<]3!#;]0BO3S5!$LX%5!$LXD!sU$!$LX%5K!|E&!v0$!#]S$5M!sb'!se+u!se3!#qh$Q5N!}Y4W!}Y;CO3S5O!t=&UO2S5P!#J2,5Q!t=$!#<i,!}b>!~B$S5R!}e0X!}e&S!}e=U!#J2,5T!t?$!#<%GYfX!},OOKS5U!#J2:RO!#3n/5S!}8=!t}$S5V!};GUO3S5W!};3W!};+}!vQ%XO!}4F!yS3GfX!#;q,X!#;q;X!#;q,XO1Q!yf%!sL-!#;q%v!|q%v!#;q,!}x%!}\%!}G%!}-5!|tM!|A7fw!u8$fw!|--!{P%!z9%!x~=5!#7>6!#7h4w!#7h6xQ5U!#6~'!x8+!wMK!s$'!v='!$[E-:!|R%YQ5!#bQ2!$}l$fT!#>l-!#c9$!#mi&4TQ!$0i$!#Hz'!#N8%!vz:!tA+!$lA+!#I\1F!}>,G!#?#F!#?i$1!#4}7CO3S5!$xQ%5!$xQC!sU%!$xP%5[Q5P!sU/!sX'5!$#h$Q5O!#4_3X!#4_:DO3S5\!#4_%VO2S5]!#?@9U!#4\?TO!}1$^!#4\/Y!#4\%_!#4\<V!#I\VZ!#4[P!#I\,!#6M-5_!#4D<V!#>VJVO3S5`!#4A2`O!#4A%4<O2!s$K!#IZ%2efYO2S5aQ1;fY!#=u%b!y11GfZ!#4[,Z!#4[;Z!#4[,ZO1Q5]O!#4[7x!sL$fx!#IN05aQ5bO2S5!$Ss,2ef!%&L$fX!ti&dO2S5e!tH/!y^%fQ5C!t:0Z!#JA$9fU!}k/!#Xn$!#m~&4`Q!$/J$!#?Z%!#|k$}Q!}t>!#Y:$!zb%G!z:,H!#IYG!$h_0y!uP%y!}ED!|D$!$Qu%5h!vu2!}E+!%&]%5!%&]3!|#%!}E7E!#IY'WO!#IY:V!}?@U!t8%!}<-Z!}<&!$Qu=W!#IYVx!#8o6y!#8o6z!}{7[!}}Q!#IY4!#3r,5!$Qu=W!~%KWO3S5!$Qu25!$Qu'4:O2!s$SQ!}|%Z!|9&k!#IW/ZO2Q5kO2S5!$Qn/fXO2S5mQ!|g%!#]Q-Z!#J2$9fW!#I-'oQ!#Sg'!#m$'4jQ!$&K$!|R&!#bH$!$-],!|^5!#SQ$!yu%I!yP,J!#I-D!$\Z$!#<//!#;/0FO3S5!%\A%5r!|hD!sU$s!|h&s!{r&!v0$t!uD%u!sb'!se+u!se3!$Op%5!$Op4[!}-;GO3S5!#[H$@!#6}$x!#I--!#dt$!#<;,!}7>!}o$S5!%[U/f\!}:&!%[@<fY!#I--|!t?$!#;SG]f\!|ZOOKS5}!#I-:VO!#3C/5!%[i<!t}%S5~!|hGYO3S60!|h260!|h+_!vQ$6!%3-G!xj1Gf\!#;O,\!#;O;\!#;O,\O1Q!yd%!sL-!#;O%z!|o%z!#]w6[!t6$f[!#T?&6!sE$!}s%!}^%!}E5!}3M!|X7f!%+T$f{!#IE-!{g$!zP%!y==5!#7&6!#7T4{!#7T6|Q5}!#IE+!xO'6!%7lQQ!#5+1YO2S63Q5b!w=0Z!#?4$9fX!#>R,!#am$!#ld'5!uz$Q!#I?-!$8K,!vt5!tA+!$`'+!#I?1J!}O,K!#>eG!$r'-!#561GO3S6!$Ps%64!#56C!sU$5!zJ%65Q5x!sU/!sX'5!#O,$Q5w!#4p3\!#4p:HO3S66!#4p%ZO2S67!#>~9Y!#4m?!$yK$68!#4m/]!#4m$69!#4m<Z!#I?V^!#4lP!#I?-!#6^,69!#4U<Z!#><JZO3S6:!#4R2!y2$CO2Q4iO2!s$I!#I=+\O2S6;Q1;f\!#>?$6!$Nn/Q1Gf^!#4l,^!#4l;^!#4l,^O1Q67O!#4l7|!sL$f|!#4l6]!t6$f]!tX&=O2S6!$P2&6;Q6<O2S6!#G50!y\$@Q5k!t:0ZfY!t5%Y!}i/!#W{$!#lX&5=Q!$--$!#?i$6AQ1!#TN'!}r:!#XG$!z`%K!z8,L!}VH!$GN0}!ua%}!}CD!|B$B!vy%6B!vu2!sX'6!$u9$Q66!}C4]!}C;I!#I='[O!#I=:Z!}=@Y!t8%!}:-^!}:&C!}:=[!#I=V|!#8g6}!#8g6~!}y7_!}{Q!#I=3!#3p-6C!~#=[!~#K[O3S6D!~#3DO!~#'gO2!s$S!|/$=!$[Q-!~:%E!|E&!#j{0!#ZE$f[!#Hs&6GQ18Q!#S%$!#ki'5EQ!$$z$!|0&!$N}$!$+a-!|<4!#Rk$!yS%M!y-,N!#HsC6IQ!#;c3!#:c0JO3S6!#j{%6!#j{D!sU$!#j{%6!#j{&!v0$!#j{$6!#j{@!se$!#j{%6!#j{4_!|d;KO3S6!#j{&]O2S6!#j{-6!#j{0\!|m@!}M$S6!#j{0`!|p&!#j{=]!#Hs,6!#j{Maf`!|8OOKS6!#j{;ZO!~y06!#j{=!t}$S6!#j{G]O3S6!#j{26!#j{'5!%>&$6!#fTE!xh1Gf`!#;',`!#;';`!#;',`O1Q6!#jw9~!|m%~!#;'6_!t6$f_!#;'%YO2S6Z!sH0^!sH%^!sH&[O2S6\Q18Q!}{%!}b5!}PM!|u7p+01!$}#$!s0$!|h-!|2%!zs%6!#k]M~!#7U5!t&%!#7X4p+01AQ6!#kc+!xx+6!#kcR!#5:1!&9g$f\!#>A-c!s+$!#l,&5YQ!$+<$!#HJ'!$73-!vh5!vP'!$i},!#I+1N!}`,O!#>TG!$vH,!#5G2KO3S6!#AI$Q6]!#5GC!sU$!yQ$9Q6^Q6!#kE76!#kE%6!#kE4`!#5%:LO3S6!%b=$@f^O2S6`!#>m9]!#4~?\O!}S$a!#4~/a!#4~%b!#4~<^!#I+Vb!#4}P!#I+,!#6o-6b!#4f<^!#>'J^O3S6c!#4c2cO!#4c&DO!{CF!$Y@,!wJ%dQ6[!x{1Gfb!#4s,b!#4s;b!#4s,bO1Q6`O!#4s6!}O$!sO$!}Y%!#4y5a!t<$fa!#Vl'e!sE0!%BX$f`!#4v%fO2S6!#S7&!u6$!tD0Z!#Iu$9f]!}g/!#W`$!s~'5fQ!$+~$!#?x%h!s;$!$7$,!}p5!#X+$!z^%O!z6,P!#usG!#Lz/p+01!$rJ$!s0$!}GD!|F$i!w1%6i!w,2!}G+!#8]$Q6_!}G4a!}G;M!#I0'_O!#I0:^!}A@!#lz%!}>-b!}>&j!}>=_!#I0U!yQ%!#8\8B!#8\9C!~-7c!~0Q!#I94!#3},6j!~4=_!~4K_O3S6k!~43kO!~4'BO2!s$S!{{$Y!#I9,Z!#>k$9f_!#Hv'!{v$!#Rb$!#]S'5mQ!#uB$!{|&mQ1!$'O1!|04!#RL$!yA%Q!xt,R!#HvDnQ!#;U3!#:U0NO3S6!$X#%6!$X#D!sU$!$X#%6!$X#&`O2S6!$X#$6!$X#@!se$!$X#%6!$X#4c!|R;OO3S6!$X#&aO2S6!$X#-6!$X#0`!|[@!#g@%!$X#0d!|^&!$X#=a!#Hv-!$X#Mefd!{uOOKS6!$X#;!#6g%!|$+!$X#=!t}$S6!$X#GaO3S6!$X#26!$X#'5!zg&!$SSC!xf1Gfd!#;#,d!#;#;d!#;#,dO1Q6!$Ww8p+0!$}B$9!#3|$!#;#5c!t<$fc!#:`%~O2S70!sH0bO2S71Q1;fb!sK%72O2S73!tb/!{5$74Q6!%G#%!}{5!}iM!}67p+01!&>m$!s0$!#I7-!|K$!{4%6!$XuL!#7+%!#7\7D!#7\9EQ6!$X~+!y<+6!$X~R!v:&>!s+$!wS'63Q!$,>$!#Hv+!#Ll$!vO:!w?+!$hB+!#Hv1R!}`,S!#>HG_!s~/!#5G0OO3S7!$LY%75!#5GC!sU$6!z_%76Q6!$Ws76!$Ws%6!$Ws4d!#5%:PO3S7!$J2$@!zV%8!#>[9a!#4~?`O!{%$9!#4~/e!#4~$7:!#4~<b!#HvVf!#4}P!#Hv-!#6o,7:!#4f<b!#=hJbO3S7;!#4c17;O!#4c&lO!{#G!#Ht%ZfaO2S7<Q19faQ1^O2S7=!y'1Gff!#4},f!#4};f!#4},fO1Q78O!#4}:!%_`$!}E%!#4}5e!t<$fe!#4X%>O2S7?!sH0dO2S7@Q1;fd!sK&AO2S7!$@>0!yr$CQ7!t,,7<Q7=!s4%!#WP%!s}'6!ss$Z!#@&&7!}b%!#T5$!}z:6!#k+,S!z@,T!}^H!$s9/p+0!$[v$;!s0$!}QD!|P$!&M_%7E!w/2!sX'7!%v1$Q77!}Q4e!}Q;Q!#I$'!u}$!}K8b!}K@a!t8%!}H-f!}H&F!}H=c!#I$YE!#8J9F!#8J9G!~87g!~:Q!#I$3!#4/-7F!~>=c!~>KcO3S7G!~>3GO!~>&6!~<F!s$3Q!~?%b!~?$Q3:Q!#R>$!{j%18Q6EQ!#vX$!{d&!{@$!$&r/!{p4!#R2$!y%%U!x\,V!#HhC7IQ!#;G3!#:G0RO3S7!#j`%7!#j`D!sU$!#j`%7!#j`&dO2S7!#j`$7!#j`@!se$!#j`%7!#j`4g!|:;SO3S7!#j`&eO2S7!#j`-7!#j`0d!|C@!w<&!#j`0h!|F&!#j`=e!#Hh,7!#j`Mifh!{]OOKS7!#j`;bO!~O07!#j`=!t}$S7!#j`GeO3S7!#j`27!#j`'6>!vQ%!#eQA!xd1Gfh!#:g,h!#:g;h!#:g,hO1Q7!#j\8p+01!%gA$!#3b$!#:g5g!t<$fg!#\g&7Y!sE0f!sE%f!#:a%ZO2S7!#^k/!{,%\Q7A!tN0Z!#Ig$9fc!#\q,!~1/!}wM!}D7p+01!&Ad$!s0$!}7-!|Y%!{B%7!#k/L!#6z%!#7R7H!#7R9IQ7!#k2+!yJ+7!#k2S!v4%!#nw,1:!$'F,!#H='!#>G$!vP;!s`+!$g/+!#Hw1V!}o,W!#>?F5!$-=1o!#3`2!#jo%7!#joD!sU$!#jo%7^Q7!#jo77!#jo%7!#jo4h!#58:TO3S7!#jo&fO2S7!#jo:e!#55?!%+M$7!#jo0i!#55%!#jo=f!#HwVj!#54P!#Hw,!#6~-7!#jo=f!#=_JfO3S7!#jo27!#jo'6\O!z~E3:Q71Q7!#4x3j!#4x,j!#4x;j!#4x,jO1Q7!#ja<!%hq$!}0%!#4x5iO2S7dQ!&'|$MO2S7eO2S7!%+d0h!ta$fh!sH&gO2S7!&MZ0!y\$iQ7Z!tT0Z!#Ih$9fe!#4~,!#WB$!#kO-!#yb$!#;s%j!s;$!#T-$!}r:6!$W4,W!z8,!&[lG!$qv0p+0!'69%!s0$!}ID!|H$k!wA%7k!w=2!}I+!#jq%7!#jq4i!}I;U!#Ho'gO!#Ho:f!}C@e!t8%!}@-j!}@&l!}@=g!#HoYI!#8C9J!#8C9K!~07k!~2Q!#Ho4!#4#,7l!~6=g!~6KgO3S7m!~63mO!~6'ZO2!s$SQ71Q6~!~L$!#_y&74Q!#tC$!{W&nQ!#:g'!#Qr%!{c4!#Ql$!xt%Y!xO,Z!#HbD!$MC$!#;2/!#:20VO3S7p!zo&p!{gD!sU$q!{g&q!zq&hO2S7r!uD%!&4z'!se+u!se3!#\I%7!#\I4k!|,;WO3S7u!t=&iO2S7v!#Hb-!&<1$!#;>,!|6>!|n$S7x!|90l!|9&y!|9=i!#Hb-!%z_$!#:VGmfl!{POOKS7{!#Hb:fO!~B07y!{[=!t}$S7|!{^GiO3S7}!{^3}!{^+e!vQ%~O!{O?!xb0Gfl!#:f,l!#:f;l!#:f,lO1Q!y\%!sL-!#:f+!#Oo$!#3S$!#:f5k!t<$fk!#H`&8!#jE0!'>>$fj!#:`$81O2S8!sg'2xQ7g!tD0Z!&bW,!#:V+BQ!#:\'!}kM!}87p+01!&#Z$!s0$!#HV-!|M$!{6%!y{=5!#6a9!#797L!#799MQ7{!#HV+!y>'!xSA!s$5Q!#n$1!$&p+!#HP+!#Hx,!vJ5!s`+!$[@+!#HP1Z!}],[!#=xG!&EM1o!#3N18!%C>%8!%C>D!sU$!%C>%84Q7v!sU/!#>,'!%9k$Q7u!#4~3l!#4~:XO3S8!%C>&jO2S8!%C>:i!#4{?hO!{R$!%C>0m!#4{$8!%C>=j!#HPVn!#4zP!#HP-!#6l,8!%C>=j!#=@JjO3S8!%C>28!%C>'73O!zvC3:Q7@Q7A!xk1Gfn!#4f,n!#4f;n!#4f,nO1Q8!%Bj8!|v$O!#4f&M!#4f6!&0i+MO2S8:O2S8;!sH0lO2S8<Q1;fl!sK&=O2S8!&#b-:!yZ%?Q81!tT0Zf!$1u$fi!#4v-[Q!#4|'18Q7CQ!#y3$!#?u$8@Q18Q!$5_$!}p;7!#j?,[!z6,\!}TH!$c8/p+01!#`1$!s0$!}GD!|F$!$7{$Q8A!w=2!sX'8!#ub%8!%C=4m!}G;Y!#HN'kO!#HN:j!}A@i!t8%!}>-n!}>&B!}>=k!#HNYM!#8;9N!#8;9O!~-7o!~0Q!#HN3!#3}-8B!~4=k!~4KkO3S8C!~43CO!~4'0O2!s$S!~C$>!$4A%7\Q!#s_$!{Q&!#=7$!tc$!#QK%!{]4!#QE$!xn%]!xI,^!#HHC8EQ!#;&3!#:&0ZO3S8!%xo%8!#rzD!sU$!#bu$Q8G!zk&!~z$H!uD%!&`;'!se+u!se3!#kB%8J!|#4o!|#;[O3S8!#kC&mO2S8L!#HH,8!#kI$!#;6,!|0>!|h$S8N!|30p!|3&O!|3=m!#HH,8PQ1!#:NJqfp!{JOOKS8Q!#HH:jO!~<08O!{U=!t}$S8R!{XGmO3S8S!{X3S!{X+?!vQ%TO!{G=!x`0Gfp!#:^,p!#:^;p!#:^,pO1Q!yZ%!sL-!#:^+!%nY$!#3K$!#:^5oO2S8UQ!&/V$MO2S8VO2S8W!sK0n!ta$fn!sH&XO2S8!#jP,1:!{/%ZQ8=!tT0Z!#IM$9fk!#:^-!#iV$[Q18Q!}yM!}F7p+01!&-u$!s0$!}9-!|[%!{D%!z1=5!#6i9!#7A7P!#7A9QQ8Q!#6W'!yL+!xa?!s$7!v$'B!v-?!w4+!$Za+!#H:1^!}O,_!#=dF6!#?l/!#560[O3S8!#IL$Q8[!#56C!sU$!'k&%8\Q8!#qR/!#=q'!$ye$Q8K!#4p3p!#4p:\O3S8]!#4p%nO2S8^!#=w9m!#4m?lO!}B$!'9^/fq!#4m%!'9H<fn!#H:Vr!#4lP!#H:,!#6^-8!'9a<!te4!#4R;nO3S8!'9J28!'9J'7[O!zXA3:Q7iQ!#ue$cO2S8!%A^3r!#4b,r!#4b;r!#4b,rO1Q8^O!#4b:!%c,$!|l%!#4b5!&,A+!#V&%!%Ar0!#^L$fp!#4\%dO2S8!#s40!y\$fQ8X!tN0Z!#IC$9fm!#4\,8!#4b,18Q7iQ8bO2S8!}G$!$4k$!}k;!#Vc$!zY%_!z1,`!}OH\!u#/p+0!'uW%!s0$!}BD!|A$!%Aq%8h!w02!}B+!#tx%8]!}B4q!}B;]!#H5'oO!#H5:n!}<@!&bG%!}9-r!}9&!%Aq=o!#H5YQ!#7r9R!#7r9!~%8s!~'Q!#H54!#3x,8!%Az=o!~/KoO3S8!%Az28!%Az'7!&|;QO2O2!~@&g!~@&k!~S$YQ!#=>'!{O58!%lc,a!x;,b!#H#D!$H/$!#:o/!#9o0^O3S8!#S^$Q8!&]JD!sU$!&JK$Q8n!z]&pO2S8!zb$S8!%%/'!se+u!se3!#3X$Q8q!{q4s!{q;_O3S8r!t=&qO2S8s!#H#-!&ka$!#:{,!{z>!tv&u!{}0t!{}&v!{}=q!#H#-!#jb$!#:;Guft!{<OOKS8x!#H#:nO!~-08v!{G=!t}$S8y!{JGqO3S8z!{J3z!{J+f!vQ%{O!{7;!x^0Gft!#:A,t!#:A;t!#:A,tO1Q!yX%!sL-!#:A+!%lL$!#3;$!#:A5!$[X$fs!#9z%|O2S8!&hC0rO2S8~Q1;fr!sK%90O2S9!$PN0pO2S92Q8d!tT0Zfo!tL$fo!#:G->Q!#:M'!#j3$!#~0$!#S2$9!#im$!~1F!}V7p+01!&+h$!s0$!#H7-!|k$!{T%!zA=5!#6k9!#7C7T!#7C9UQ8x!#H7+!y\'!xq=!s$9!uz'!v$:!w@+!$Yp+!#H11b!}Y,c!#=`G!#wc=_O3S9!%@f%9!%@fD!sU$!%@f%95Q8sO!#=m6!%On%8r!#4z3t!#4z:`O3S9!%@f&rO2S9!%@f:q!#4w?pO!z&$!%@f0u!#4w$9!%@f=r!#H1Vv!#4vP!#H1-!#6h,9!%@f=r!#=$JrO3S9!%@f29!y2$CO2Q8!zPA3:Q7dQ7!y>2Gfv!#4b,v!#4b;v!#4b,vO1Q9!%@F8!|P$O!#4b&U!#4b6uO2S9;Q!&&^$MO2S9<O2S9=!sK0!#~;$ft!sH&>O2S9!#rg0!yV$@Q90!tT0Z!#I+$9fq!#4b-!}<$!#j%'8?Q!#x2$!#4b%AQ18Q!$49$!#V3%!}l48!$&8,c!z2,d!}PG!#uQ0p+01!%~-$!s0$!}CD!|B$!%@f%9B!w=2!sX'9!%@f%9!%@f4u!}C;a!#H2'!~>$!}=8r!}=@!$h=%!}:-v!}:&!%@f=s!#H2YU!#7m9V!#7m9W!~&7w!~+Q!#H23!#3y-9!%@o=s!~0KsO3S9!%@o29!%@o'8!#iAWdQ81Q3:!#Pb&!{?4!#Pc$!xP%e!x',f!#GzC9EQ!#:`3!#9`0bO3S9!#h{%9!#h{D!sU$!#h{%9!#h{&tO2S9!#h{$9!#h{@!se$!#h{%9!#h{4w!{a;cO3S9!#h{&uO2S9!#h{-9!#h{0t!{j@!|J$S9!#h{0x!{m&!#h{=u!#Gz,9!#h{Myfx!{+OOKS9!#h{;!$/k%!{7+!#h{=!t}$S9!#h{GuO3S9!#h{29!#h{'8;!vQ%!#c@9!x\1Gfx!#:<,x!#:<;x!#:<,xO1Q9!#hw<!%k>$!#3%$!#:<5!&&T+!#[;$9U!sE0!%h^$fv!#:6%VO2S9!#i;,1:!z}%XQ9!'Id2!%j#$fs!#:6-eQ!#:<'18Q8ZQ!#}T$!#:6%!}c%!#GZ$!~%@!}N7p+01!%x+$!s0$!}A-!|c%!{L%9!#i'PW!#7'9X!#7'9YQ9!#i'+!yT+9!#i'S2!uz918Q3[Q8!%Wz&!}e$f!}=,g!#=4G!#vy=cO3S9!&'_%9!&'_D!sU$!&'_%9[Q9!#hi79!#hi%9!#hi4x!#4^:dO3S9!&'_&vO2S9!&'_:u!#4[?!%q,$9!&'_0y!#4[%!&'_=v!#G^Vz!#4ZP!#G^,!#6L-9!&'_=v!#<TJvO3S9!&'_29!&'_'8!#]`=Q3:Q8<Q8!$u&3z!#4F,z!#4F;z!#4F,zO1Q9!&';8!|:$O!#4F&Y!#4F6!&$^+!#4F%a!sE0x!sE%x!#4F%bO2S9!$:?/!yN%dQ9V!tN0Z!&L:$9fu!#4F,!#Ut$!#iC'8fQ!#w<$!#4F%!#4d$;Q!#Gz'!#4R4!#U^$!zR%g!z&,h!}HH!$cI/p+01!}9%!s0$!};D!|:$!'cB$Q9f!w72!};+!&'U%9!&'U4y!};;e!#GV'wO!#GV:v!}5@!%%8%!}2-z!}2&g!}2=w!#GVYY!#7Q9Z!#7Q9[!}z7{!}|Q!#GV4!#3q,9g!~$=w!~$KwO3S9h!~$3hO!~$'WO2!s$S!~=$:!~F$!{949!%>=,i!w},!+`&CS9iQ!#:D-!#9R5fO3S9!+ae%9j!{=D!sU$!$[X%9k!zG&!yR$!#yf$9m!{J3!z{0!se$!$&=$Q9n!{[4{!{[;gO3S9o!t=&yO2S9p!#GP-q!{d0x!{d@!|D$S9r!{g0|!{g&s!{g=!+\m,S9t!{j;!zz5}f|!z~OOKS9u!#GP:!$H_%!{1+s!{1=!t}$S9v!{4GyO3S9w!{43w!{4+!#6n%x!zu8!xZ0Gf|!#:-,|!#:-;|!#:-,|O1Q!yT%!sL-!#:-+!#@W$!~y%!#:-5!&$]+!#:-%y!sE0z!sE%z!#:-%zO2S9{!t\/!z{%|Q9!&#'2!uu$9fw!#:--?Q!#:4'18Q9!t%$p!#:-'}Q18Q!$2i$!#[0%!~#:!}L7p+0!+q%$;!s0$!#GN-!|a$!{J%!z7=5!#6K9!#6{7\!#6{9]Q9u!#GN+!yR'!xg9!s$=!un'!ut-18Q!'_Q'!#h/1j!}<,k!#=,G!&d1/!#4{0gO3S9~!z>%9~!#4{CgO3S:0!zG%:0Q9pO!#=:6!%M2%9o!#4]3|!#4]:hO3S:!'NG&zO2S:!#=@:y!#4Z?!w?$S:3!#4Z/}!#4Z$:4!#4Z<z!#GOV~!#4YP!#GO-!#6K,:4!#4B<z!#<MJzO3S:5!#4?1:5O!#4?%9!&2V;Q3:Q8UQ8V!xc1Gf~!#4E,~!#4E;~!#4E,~O1Q:2O!#4E:!%^;$!|C%!#4E5!%~n+MO2S:6O2S:7!sH0|O2S:8Q1;f|!sK&9O2S:!'Dl0!yR$;Q9!'a+0Z!#HT$9fy!#4K-WQ!#4Q'18Q9@Q!#vj$!#4K$:<Q18Q!$2X$!#UE%!#4W3!#U?$!zV%k!z-,l!}LG8!vj0p+01!%o|$!s0$!}?D!|>$=!wA%:=!w=2!sX':!x0&:1!}?4}!}?;i!#GS'{O!}9;z!}9@y!t8%!}6-~!}6&>!}6={!#GSY]!#7V9^!#7V9_!}~6p+01@!~'Q!#GV3!#3x-:>!~/={!~/K{O3S:?!~/3?O!#?H&!%Q,QO2O2!~F$d!~O$!{6-!#O{$!xG%m!wz,n!#GPC:!#~L$!$Cg=jO3S:!+q$%:A!{:D!sU$!#p?%:B!zD&!~S$!+C?$:D!{G3!zx0!se$!'[M%:!'[M3!xS$!{[;kO3S:!'[P&}O2S:!'[P-:!'[P0|!{d@!|D$S:!'[P/p!%mu$!{j$!'[S=}!#GV,:!'[SLp+01B!t1$!{/ROKS:!'[\;zO!}|0:!'[\=!u-$S:!'[\G}O3S:!'[\2:!'[\'9=!v]%O!z|6!xg0G!ug$!#:A+!s5&!#:D8!sR-9!s5,Q!ym%!sR-!#:J+!%hd$!#37$!#:J4p!&#62!#Go$:P!sK/!&%Y$;f~!#:J%QO2S:R!th/!{B%SQ:9!tT0Z!#Hp$9f{!#:J-cQ!#:P'18Q9X!#|R%!#:J%TQ18Q!$2^$!#[I%!#:V3!~F%!}k7p+01`!uE+!+8T-!}$%!{f%:!']+L!vV%!#7?8`!#7?9aQ:!']5+!yb+!xw7!s$?!uh'!#^?&!'_O'!#Gi1n!#5?+o!#=CG!+MP1o!#3C2!'Zv%:!'ZvD!sU$!'Zv%:VQ:!'Zv7:!#w0%:F!#4v6A!#4v:lO3S:!'Zy&~O2S:!'Zy:}!#4s?|O!yl$Y!#4s2B!#4s%!'Z|=~!#GoUp+01Cp!#4uX!#G{,!#6s-:!'[0=~!#<rJ~O3S:!'[02:!'[0'9!#]J9Q3:Q8~Q90!xs1G!u]$!#4a0C!#4a>C!#4a0CO1Q:XO!#4a:aO!#4a&a!#4a9!%}q/!#4a%\!sK3A!sK+!+bI$S:]O2S:^!tn/!yq%_Q:Q!tZ0Z!#I:$9f}!#4g-{Q!#4m'18Q9d!#w'%!#4g%`!s;$=Q!#HW'!#4s4!#U|$!zu%o!}n,p!}nH!$a{/p+0!,E|%!s0$!}aD!|]$!vv%Q:a!wC2!}a+!'[O%:W!}a7B!}a;m!#H6&!{T$O!#H9:~!}^@!+Ag%!}[1C!}[&!%GF<!tA'!#H?Va!#7~9b!#7~9c!~N:Dp!~S\!#HK4!#4W,:!%HN<!um7!~Z;!sR%3S:!%HT2:!%HT'9UO2!s$SQ8~Q8|Q3:!{N&!#Ps$!xY%q!{B,r!#HKDdQ!#;--!#:55nO3S:!%j-$Q:e!{RD!sU$!#q4%:f!zY,AO2S:!%:q$:h!{b3!{80!sh$i!t?&i!{s7D!{s;oO3S:j!tC,BO2S:k!#HQ-l!{|/!tf$!|#?!xX'2S:m!|,3E!|,&n!|,@B!#HZ-o!|0;!{@8F!t4$!{J^OKS:p!#Hf:~O!~Q0:n!{U@!u=$S:q!{XJBO3S:r!{X3r!{X+a!vr%s!{=41!#;/3E!#;/0E!#;/>E!#;/0EO1Q!z1%!sR-!#;/+!%]X$!s0$!#;/9!%~i/!#;/%t!sK3C!sK+!+33$S:uO2S:!+s+,!#9#$!{g$wQ:!'p^0Zp!#Iz&!tX$!,E[-!#]#$!#jR'9|!#}u%cO2S:!z9$y!s>$UQ!#IH'!#;G4!~w%!~D7p+01d!u2+d!#H|-!}V$!|9%!zr=5!#7L9!#7|7d!#7|9eQ:p!#H|+!yu'!y/5!s$AQ!$WX'!']V'!#Hv1r!#5j+s!#>-G!%=1=oO3S:!#oD$Q:z!#5gC!sU$!#NH$Q:{Q:kO!#>;6!#xV%:j!#5F6E!#5F:pO3S:|!#5F+CO2S:}!#>A8p!#?+$!#5C@AO!{K$~!#5C2F!#5C$;0!#5C?C!#I&Y!~8$!#5Ea!#I6-!#7R,;0!#5-?C!#=]MCO3S;1!#5'1;1O!#5'&!$Z~7Q3:Q9;Q9!&lZ2!um$!#510G!#51>G!#510GO1Q:!+bL8p+01!%]c$!s0$!#519!%~'/!#51$;!sK4E!sK+!,,F%;3O2S;4!tn/!vd&S;5Q:uO!#513B!tX+B!#51-RQ!#57'18Q:;!#xx%!#IC$;6Q18Q!$4M$!#WV%!#5:3!#WP$!~;%s!~;,t!~;G9!%n&3f!u_+f!~-DpO3S;7!wS%;7!wL2!~-+!+bK%:|!~-7F!~-;q!#IC-!s^$!~$;C!~$CB!tD%!}}1G!}}&8!}}@D!#IIYe!#8K9f!#8K9g!~m:Hp!~rh!#IU4!#5,,;8!~v@D!~vNDO3S;!%IY2;!%IY'9yO2!s$SQ9;Q9VQ3:Q!#R7$!{N%u!{N,v!#IOC;!#>|$!$Er=rO3S;!,6Q$Q;;!{^D!sU$<!{^&<!ze,EO2S;!#eE$;>!{n3!{D0!sh$!+;%$Q;?!|#7!,3t;sO3S;@!tC,FO2S;A!#IO,;B!|03E!|0C!tM$S;C!|33!,4;%;D!|3@F!#IO,;E!|6;!{F8J!t4$p!{PiOKS;F!#I[9p!#;$%!~f-;D!{^@!uL$S;G!{aJFO3S;H!{a3H!{a':7!w%%I!{D21!#;Q3I!#;Q0I!#;Q>I!#;Q0IO1Q;!,hJ8p+01!%^^$!s0$!#;Q9!&#O/!#;Q%J!sK3G!sK+!,B;$S;KO2S;L!tn/p!{t'MQ;3O!#;Q3D!tX+D!#;Q-^Q!#;W'18Q:S!$#~%!#;Q%NQ18Q!$5p$!#^@%!#;]3!#3%$!~N7p+01h!u/+!,?#-!}`%!|C%!z|=5!#7\9!#847h!#849iQ;F!#7/'!yp+!y&3!s$C!#5_/v!#5_+w!#>/G!$N:1o!#3`2!&$%%;O!#5\C!sU$!'~Z$Q;PQ;AO!#><5;!#r3$Q;@!#5;6!+yd;tO3S;Q!#5;+GO2S;R!#>B<F!#58BEO!yZ$S!#582!+yy%;T!#58?G!#IDYKp!#5:p!#IP,!#7S-;T!#4x?G!#=XMGO3S;U!#4u2!,5M&Q:R!zN63:Q9|Q:x!yA1!u^$K!#4{0K!#4{>K!#4{0KO1Q;RO!#4{:!%^c$!s0$!#4{9!%~b/!#4{%V!sK3I!sK+!,,M$S;WO2S;!+PB/!vb&S;YQ;KO!#4{3F!tX+F!#4{-vQ!#5%'18Q:_!#zW%!#4{%Z!s;$7Q!#Ir'!#5/4!#Wz$!~E%w!~E,x!~EHW!u73j!u_+!$M6D!}4$!$_b%;[!wL2!~8+!+Kc$Q;Q!~87J!~8;u!#IN-!,pg;!w9$!~2C!xd&!~/1K!~/&\!~/@H!#INYi!#8@9j!#8@9k!~w:Lp!~|t!#IZ3!#5C-;\!#3$?H!#3$MHO3S;]!#3$2]O!#3$&!+]TQO2O2!#`_%y!|+$Q3:!{[&y!{[,z!#I[D!|x$9!#]C=vO3S;!&1]%;_!{kD!sU$`!{k&`!zr,IO2S;!#f4$;b!{{3!{Q0!sh$!%3Z$Q;c!|47L!|4;wO3S;d!tC,JO2S;e!#I[-f!|=3I!|=C!$xT$;g!|@3M!|@&h!|@@J!#I[-i!|C;!{S8N!t4$p!{]uOKS;j!#Ig=!,+s1;h!{k@!uX$S;k!{nJJO3S;l!{n3l!{n+!',P$;!,&;/!yB1!uk$M!#;h0M!#;h>M!#;h0MO1Q!zH%!sR-!#;h+!$]w$!s0$!#;h9!&$^/!#;h%n!sK3K!sK+!,6K$S;oO2S;!'J8/p!{~'qQ;WO!#;h3H!tX+H!#;h,!#^{$!#m4':w!$%[+!#;k%r!s>$PQ!#J4'!#;w4!#^_$!~[7p+01l!u2+l!#Ih-!}m$!|P%!{1=5!#7v9!#8N7l!#8N9mQ;j!#Ih+!yq';!,0@Q!uV'!$nd,!#532wO3S;!&z1%;s!#53C!sU$!-DI%;tQ;eO!#=x6!#oz$Q;d!#4j6!,'l;xO3S;u!#4j+KO2S;v!#=~<J!#4gBIO!x|$w!#4g2!,+%%;x!#4g?K!#I2YOp!#4i|!#I>-!#76,;x!#4O?K!#=<MKO3S;y!#4L2yO!#4L&v!yz43:Q!$b30!yw1!xD$!#rI%;!#rID!sU$!#rI%;{Q;!t>$S;|!yz4!&0W%;u!yz7N!yz;yO3S;}!yz,LO2S;~!#;f,<0!y}3K!y}CJ!tq$<1!y}3O!y}%<2!y}@L!#;f,<3!z$PPp!z,~fxOKS<!,kF+!|U/<2!z-@!uI$S<5!z1JLO3S<!,2n2<!,2n':!%%g$<!,2\,!yU1!uP$O!#;U0O!#;U>O!#;U0OO1!y~&!sR-!#;U+!%ff$!s0$!#;U9!&-S/!#;U$<8!sK3M!sK+!,>[%<9O2S<!$^0/p!#5L%<;Q;!,><1p!#QO&!tX$J!#;U-LQ!#;['18Q;5!t5&!+W{&S<!$$N$\Q!#Pf'!#;a4!#^c$!#Ge${!#Ge+|!#PBG{!u:3n!ub+n!#<,-!}{$!|o%!{P=!#<,7m!#<,9n!#<,9oQ<4!#<,'!zG+<!,97Q!#5-?yO3S<!,f@$Q<=!#5-C!sU$!-N=%<>Q;~O!#<#6!$dg$Q;}!#5'6!,4k;zO3S<?!#5'+!yt$@!#<#<L!#5$B!,4q$<A!#5$2!,4t%<B!#5$?M!#<#YQp!#5&~fzfy!#<,,!#7U-<B!#4}?M!#<,MMO3S<!&4D2<CO!#4z%;4!yx23:Q:8Q:9!yO1!uN$Q!#5$0Q!#5$>Q!#5$0QO1Q<@O!#5$:!%aG$!s0$!#5$9!&%_/!#5$%D!sK3O!sK+!,@p$S<EO2S<!,vR/!v^&S<GQ<!$Xi1p!#Jg&!tX$!,2%-!#_+$!#m/';M!t5&!,2+&S<!$Wl$tQ!#I~'!#544!#^h$!#5$$}!#5$+~!#5$F:!#7<220!ub'20!~ID!}E$!&dx$Q<I!wO2!sX'<!#wk%<!#wk7!,1g;{!#^D-NO!#^D=M!~CC!%@g%!~@1!,1j%<J!~@@N!#^DYo!#7m820!#7m821!#309Rp!#35~!#35%!#^V3!#5f-<J!#39?N!#39MNO3S<K!#392KO!#39&!#:=;!s$=Q:8Q:6Q!,LX/!#:Z-|O3S<!#Ts$Q<!&VQ&S<M!{:=!sX$N!{:&N!zA,OO2S<!+{3$<P!{J3!zx0!sh$!#fy%<!#fy7R!{[;}O3S<R!tC,PO2S<S!#I'-T!{d3O!{dC!|J$S<U!{g3S!{g&V!{g@P!#I'-W!{j;!zz8T!t4$p!{+~!{++OKS<X!#]}=!#9D%!{:+V!{:@!uj$S<Y!{=JPO3S<Z!{=3Z!{=+!#ML%!&2o'!yP1!u[$S!#;H0S!#;H>S!#;H0SO1Q!zV%!sR-!#;H'2!sR%!#3i$!#;H8!&/h/!#;H%!$_G3Q!sK+!,;p%<]O2S<!$_G/p!|4'_Q<EO!#;H3N!tX'1N!#;H-pQ!#;N'18Q;Y!t5&!+Wi&S<!$$?$!sS%!#^N$!#;T3!#^E$!{y+@!{N0A!#;NGR!u@222!uh'22!#;N,!~Y%!}<%!{u=5!#819!#8a72!#8a93Q<X!#IP+!zK'<!&9NA!s$3Q!#5B>}O3S<!$aa%<aQ<!-Sc7<!-['%<R!#4y6!,3%;~O3S<b!#4y+QO2S<c!#=\<P!#4vB!#6z%d!#4v2!,32%<e!#4v?Q!#HyYUp!#4x~!#4x2!#I,-!#7W,<e!#4^?Q!#<rMQO3S<f!#4[2fO!#4[&!'37/Q!,Ht+o!xI3gO2S<h!y/$!-4f$!y}1!uh$U!#5,0U!#5,>U!#5,0UO1Q<cO!#5,:3!#3S&23!#5,9!&&w/!#5,%i!sK3S!sK+!,?f$S<jO2S<!,?+-:!w$&S<lQ<!$YE5P!tX'1!,14-!#X<$!#lq';q!t5&!,10&S<m!s>$JQ!#Iv'!#594<!$e>+p!$LB$!{]-!,0{G:!#7G224!uh'2!&&7D!xV$!&8Q%<n!wU2!~}+!/5X%<b!~}7!,0q:p+01@!#IX-RO!#IX=Q!~zC!'7j%!~w1!,0w%<o!~w@R!#IXX23!#7u94!#7u95!#3g9Vp!#3l~!#3l5!#Id4!#6Q,<o!#3p?R!#3pMRO3S<p!#3p2pO!#3p&VO2!s$SQ!#3w$!#4;-p!y_'!-03&!{07!uu$O3S<!''%%<q!z7,SO2S<!''+$<!''+?!sk+!''/%<t!{W7V!{W>BO3S<!#rU,TO!{Z-S<v!{]3S!{]C!|C$S<!#rU3W!{`&!#rU@T!#IQ-!'ngLp+01X!t4$p!z}~!z}5OKS<z!#IZ=!,2?1<!#s0@!us$S<{!{3JTO3S<!'o`2<!'o`';n!wP%!%@-%!yZ1!uN$W!#;Q0W!#;Q>W!#;Q0WO1Q<!'+0;2!&:X$!#3i$!#;Q8!&16/!#;Q%~!sK3U!sK+!,:e%=0O2S=!$]T3SO2S=2Q<jO!#;Q3R!tX'1R!#;Q-FQ!#;W'18Q<;!t5&!+X&&S=!vt$!$>w$!#^O%!#;]3<!&vZ+p!$LB$!{U-E!#;QG!$p2226!uh'26!#IX-!~c$!}C%<!'pjO25!#8a96!#8a97Q<!'pj+!zI+<!'pjR!#4e4<!#y%%<!#y%7W!#4Q=CO3S=4!#4Q+UO2S=5!#=0<T!#4QB!,2%$=6!#4Q2!,2+%=7!#4Q?U!#I+YYp!#4S~!#4S8!#I2-!#78,=7!#46?U!#<@MUO3S=8!#431=8O!#43%<!+rD,!#I0,s!xP69O2S=!sH$=9Q=5O2S=!%>&1!u^$Y!#4c0Y!#4c>Y!#4c0YO1!t#$O!#4c87!#31&27!#4c9!&+;/!#4c$=<!sK3WO2S==!sN&!,>m$S=>O2S=!$WA3!{0$@Q=0O!#4f3T!t['1!,0b-!#X'$!#lS'<G!t5&!,0e&S=AQ18Q!$7u$!#Wm%!#4r3<!$VG+p!$L,$!{j-!,0XG!$og328!v8'28!#I90=:Q=!,33,!wf'=!&Ly%=4!~l7X!~l>D!#Hp-VO2S=B!~i=U!~iCTO!#=7/!uz%!,06%=C!~f@V!#HsY7!#7898!#7899!#3V9!y=$!#3[~!#3[5!#Hv3!#6C-=C!#3\?V!#3\MVO3S=!&Br2=!&Br'<8O2!s$SQ!#3b$!#4%2DO3Q=B!#Hv+!#3G'!z52EO3S=!%Wz%=!%Wz7Z!zs>F!zs/XO!#H1-=F!zs3W!zsCVO!~I$G!zv3[!zv&H!zv@X!#H1,=I!zy;!z18\!t4$p!z;~!z;5OKS=J!#H1=!,0o1=H!zC@!us$S=K!zFJXO3S=L!zF3L!zF+!#qq$=!#9v5!u8$[!#:J0[!#:J>[!#:J0!sR$!yH'WO2S=NO!#:W:9O!#:W&9!#:W9ZO2S=O!#8{%!,/e%=PO2S=Q!sQ3YO!#;&&!,;3%=RO2S=!+7l3!tb$TQ=!&BB1p!#IR&9!s0$!#:Z-kQ!#:`'18Q<_!t5&!+W@&S=U!s>$!sD%!#]B$!#:f3<!'aF+p!$Jw$!{f-I!#:ZG!$np2!/Zi%!s0$!#\mBp!~h'!%V5%=VQ!w^,!~$%!|a=5!#8+9!#8\7:!#8\9;Q=J!#7&'!{-+!z@%!s$MQ!#3|4X!#3|B!,0W$=W!#3|2!,0Z%=X!#3|?Y!#G\Y]p!#3~~!#3~8!#G\,!#6c-=X!#3a?Y!#:~MYO3S=Y!#3^2!}1$CO2Q<^!wo+!#\,/!#9L1GO3S=!&GB%=!&=,&S=[!xF0\!#:5=H!#:5-ZO!#:5'S=!'#z/!#4m%]!#4|0]!#4|>]!#4|0]!#4|-YO2S=!&Bc;!/db%!{R%!#4|8\O2S=^!#3E%!+~J%=_O2S=`!sQ3[O2S=a!sQ&!,31$S=bO2S=!$V43!te$dQ=R!#5#4X!#5#'!,/~-!#W-$!#k_'<l!t5&!,0%&S=e!s>$DQ!#I&'!#534!#Vg$!wt+J!|i0!,/tG!$nt3!/fE%!s0$!#5#F!y]$!%Q#%=fQ!wa0=[Q=\O!#G~3Y!#33B!%Z?%!#300!,-u%=g!#30?Z!#G~Y;!#6H9<!#6H9=!#3x9^p!#3}~!#3}8!#G~4!#6e,=g!#3~?Z!#3~MZO3S=!&CB2=!&CB'<!'zmE!s$3Q!#3v1]!#3v=IO3S=i!~h,!}T$j!#3|&Q3:!sp0[!y{CZO!|t$k!y~3_!y~&l!y~@\!#G--m!z%;!y98`!t4$p!yC~!yC5OKS=n!#G-=!,-`1=l!yK@!us$S=o!yNJ\O3S=!#pF2=!#pF'<i!wP%qO!#G+6_!#9-0_!#9->_!#9-0_O1Q=jO!#8y:!&0E$!~'%!#8y8^O2S=r!#7?%!+zD%=sO2S=!%W,3]O2S=u!sQ&!,7>%=vO2S=!/1,/p!zv'xQ=!&An1p!&S-&9!s0$!#8y-?Q!#9#'18Q=!#H1&!+UD&S=yQ18Q!$4R$!#['%!#9,3=!&Lx+p!$HB$!{Z-M!#8yG!$l,2!/yI$;!s0$!#8yF!}w$!,Hc$Q=z!wa2!s['=!%bY%=!%bY7^!~~>J!#?v-\O!#|l1!}[=5!#8-9!#8^7>!#8^9?Q=n!#H$+!|$'=qO2!s$OQ!#3QQap!#3V~!#3V8!#F^-!#6;3!,1+$!#3C?]!#9hM]O3S={!#3@2{O!#3@%=!&@]%!#gB,!y&2KO3S=|O2S=}!yk$!%Ov$S=~!zg1Gp+01a!#3p0a!#3p>a!#3p0a!#Ex-]O2S>0O!#3}:?!~B'2?!#3}9`O2S>1!~C&!+yK%>2O2S>3!sQ3_!}8'1!,05%>4O2S>5!u%/!tb+6Q=vO!#3z3\!t^'1!,+o-!#Ta$!#hC'=@!t5&!,+r&S>7Q18Q!$3G$!#TK%!#4-3!#TB$!}s+N!yA0!,+eG!$dR32!&1#'2@!#3zFKO3S>8!wr%>8Q!w^18Q=}Q=~O!#3j0`!#3j=LO3S>9!xZ,!vN$!#3m-!#@[1!#?i@\O!#<d/!v6%!,+W%>:!#?f?^!#FfY?!#5-9!,3x92A!#4$9bp!#4,~!#4,8!#Ff3!vp5[!vp1>:!#49?^!#49M^O3S>!+dc2>!+dc'<!+%FQO2O2Q!#4C$>9!$1b+!#8GJdp+01cp!wO~!wO5OKS><!wB>!,&J3p!%r:$!{4$=!wO@`O2O3S>>!#Gw%>?!wUD`O3S>@!wU3@!wU'=!,@o$>!'}M2!ta$!#860c!#86>c!#860c!#86-_O2S>BO!#86:!,2q'2A!#869!&-B/M!sH7aO2S>C!sK&!,3D$S>DO2S>E!t{/!t\+FQ>4O!#803^!tX'1^!#80-cQ!#86'18Q=T!t5&!+QQ&S>GQ18Q!$/~$!#WT%!#8<3=!&JT+p!$Cw$!xj-Q!#80G!$gZ22!&4N'2B!#80FMO3S>!%2L$Q>HQ!wX1!s[+u!s[6!%HV$Q>I!#E@6b!#8T=N!#E@-`O!#8Q=_!#8QB^!|C1>=!#8D?`!#8DY!,3`92!,3`92CQ><!#6j'!}M'Q>AO2!s$OQ!}~FaO3S>!06M2>!06M'=!$T/$3:!slAbO3S>KO3S>L!so1!$dy'=QO2S>!$UP1!~^$e!~m1e!~m?e!~m1e!~m/!}b$!#pu<CO!~m'C!~m:!%~L/!~m8cO2S>!#q?&!,'2%>PO2S>!#q?,!~m%aO2Q>!$Q:0Z!yX&!~j&`!~j/wQ!~p+18Q=d!t2&!,#p$S>RO2S>!#D@$<Q!#DF'!~y5=!%PM+p!$;;$!~m-!,#fG!$_#32!&+4'!0ChDp+01OO3S>!07M%>TQ!wX1!~m;!s[$!&I2%>U!~m7d!~m>P!~m/bO!~m>a!~mC!+U>%!#6F0!,#y%>!$hf@b!~zZ!,-~92!,-~92E!#?y9f!ty$p!#@'~!#@'3!#D@E_!vp1>!$i_@!vc2>LQ>!#usQO2Q!#431!#4_6cO!0W]'=!%Q6&!sV?dO3S>!+n{&S>XQ!#nk-!#4y'g!#4y0g!#4y>g!#4y0g!#4y-!~R$YO!#4y:!,&['2E!#4y9!%}g/!#4y7e!sH+!,''%>!+``0:!tV&Q>PO!#4s3b!tO'1b!#4s,!#RT$!#_V'=x!t/&!+I`-!$$@$=!#4y9!#R2$!}d+T!}<0U!#4mG!$^g22!&'p'2F!#4mFQO3S>!%^E%>[Q!wL1!#4m:!s[$!'5$%>\!#4m6f!#4m=R!#4m-dO!#4m=c!#4mB!+wr1!vW%g!#4m%]!#4m?d!#4mY!,'I92!,'I92G!#4m9h!ty$p!#4w~!#4w3!#4mE!,/51>]!#4m?d!#R/9>!+{O%>XQ=`O2!s$S!s^$wQ3:Q=rQ=!/m\/!#3q%i!#4$0i!#4$>i!#4$0i!#4$-eO2S>^O!#4$:!+{t'2G!#4$9!%vn/!#4$7g!sH+!+|D$S>_O!#4$3eO2Q!#4@1Z!w#&!#4$%d!#4$-EQ!#4-'18Q>6!t/&!+xn-!#7W$!#N3%!#443>!0+]+p!$4h$!|O-!+x^G!$W>32!%|G'2H!#4$FSO3S>!%bZ%>`Q!wL1!#4$:!s[$!+Z&$Q>a!#4$6h!#4$=T!#4$-fO!#4$=e!#4$BdO!#4$5!+xq%>!&XQ@f!#4$Y!,#w92!,#w92I!#4$9j!ty$p!#42~!#423!#4$Ec!vp1>!&YG@f!#_1MfO3S>!&YG2>!&YG'=tO2!s$SQ=rQ>4g011]S>d!zn-Gp+01kO1O2S>e!#4O+k!#4O%S>fO!#4R6!sX&g!#4U+k!#4U-gO2S>hO2S>iO2S>j!sh-!#4[+IO2S>k!#4^%!+{Z$S>lO2S>!-~/,!#4B$jO2S>n!#3<%!+gb%>oO2S>p!sQ3!t?$!$v;&!+|9%>rO2S>!#7>/!tt+tQ>_O2S>u!sD-Z!wx&S>v!#4|%fQ1^O2S>wO2S>xQ18Q!#Pa$!#\V'>F!tA&!+CR$S>yO2S>zQ18Q!#{S$!#PQ%!#5<3!#PE$!~#+X!}W0Y!#50BS>{Q1!#nF,!#53'JO2S>|!#56%!'fx$S>}O2S>!#r91!#5<1UO3S?0O2S?1Q19Q?0Q!x6$?2O2S?!#pm'!#5E:!sd$4O2S?5Q1;Q?!$V>$S?6O2S?7!#4`/j!#5N%S?8!#5Q6V!#5Q-!+e4$?9!#d,%?:O2S?!$\m$!sx-g!#5Z%S?<!}k<!+qo1!w+%k!#5]$?!#\J@hO2O3S?!#eZ&?!w9%!#5cJ!+}?92!+}?92K!#5c9l!u#$p!#5m~!#5m3!#5c+S?@!vy<!,%-1?!#iH@!vl&A!vl'!&@n$!#5l>hO3S?CO3S?!%MD$!#5o&?C!#5o%S?EQ>3O2S?FO2S?GO2S?HO2S?IO2S?JO2S?KO2S?LO2S?MO2S?NO2S?OO2S?PO2S?QO2S?RO2S?SO2S?TO2S?UO2S?VO2S?WO2S?XO2S?YO2S?ZO2S?[O2S?\O2Q>dQ>eQ>!wF$!#qC%4!s;$jQ?\!s/$gQ>!ws$!$9I%!sD%mQ?[!s/$kQ>!xH$!#m`%!sD%pQ?Z!s/$nQ>op!$|z%!sA%sQ?Y!s/$qQ>rf{fz!s>&uQ?X!s/$tQ>_fwfv!s>&xQ?W!s/$vQ>wfsfr!s>&QQ?V!s/$OQ>Pfofn!s>&EQ?U!s/$CQ>Dfkfj!s>&zQ?T!s/$FQ>yfgff!s>%=tQ?S!s/$rQ=sfcfb!s>&wQ?R!s/$uQ=vf_f^!s>&`Q?Q!s/$^Q=_f[fZ!s>&cQ?P!s/$aQ=bfWfV!s>&QQ?O!s/$OQ=PfSfR!t^&SQ?N!s>$dQ>RfOfN!s>&{Q?MfM!s@$?Q?L!s/$=Q=>fIfH!sI&~Q?K!s/$|Q>}p!#Y%+!sD$?3Q?J!s/$1Q?2fAf@!s>&;Q?I!s/$7Q?:!s/$5Q?6f9f8O4Q?8f=f0O1Q?9f0i243H52pB2124i253H50pB0125!sq&?Q?HQ?<f<!sY%>f0!sR%!sK%!sI$BQ?GQ?@f8!sI%A!sI6DQ?Ff!s1%EQ>3f3!uJ$1Q>!0rp$4!s$Ui263H51!t2$6i273H49!s3$7f0O5!tI%i283H48!s3$8!s=+7i293H46!s3$9!s=+8i2:3H42!s3$:f2O5i2;3H47!s7$;i2<3H4!uJ%<f3!s[&9i2=3H3!s3%=!s[%>3H4!s7%>!sr&1!sT&<!sM/?3H43!s7$?i2@3H4!w>%@!sT+:!sT/A3H4!uc%Ai2B3H3!uL%B!sT+@!sT/C3H3!v+%Ci2D3H3!u;%D!sT+B!sT&!us'Di2E2H!tP%E!sj%F3H3!vB%Fi2G3H3!t{%G!sj+=!sT/H3H3!v;%Hi2I3H3!t{%I!sT+G!sT/J3H3!w/%Ji2K3H2!t{%K!sT+I!sT/L3H3!ti%Li2M3H2!uD%M!sT+K!sT/N3H2!v;%Ni2O3H2!sJ%O!sT+M!sT/P3H2!u\%Pi2Q3H2!u\%Q!sT+O!sT/R3H!{=&Ri2S3H2!u\%S!sT+Q!sT/T3H2!u\%Ti2U3H1!u\%U!sT+S!sT/V3H2!u\%Vi2W3H1!u\%W!sT+U!sT/X3H1!u\%Xi2Y3H1!sJ%Y!sT+W!sT/Z3H1!u\%Zi2[3H1!u\%[!sT+Y!sT/\3H1!u\%\i2]3H1!u\%]!sT+[!sT/^3H1!u\%^i2_2H!u[%_!sS+]!sS/`3H1!u[%`i2a2H!uZ%a!sS+_!sS/b2H!uY%bi2c2H!tT%c!sR+a!sR&6O5i2d2H!uW%di2e2H!sH%ef5O5i2f2H!uE%fi2g2H!ur%gffO5i2h2H!u3%h!s+$2fe!t+&!1@0$Ef1O5!#=Y$fhO2f0O6Q1!0S50!0Ro$1VfGO!#Tk$VfF!s0%!0Rw-1Vf@!sF+>!sF&!#He$Vf;!s@+:!s0+9!s0+8!s0+7!s^&!0S;,1Vf!0yg%!0R{5O!#A=-fiO2Q!0Xu+!sG$_!s+$V!s+$WQ1Vf=O!0r8U!+?12!1+j5Q3]O4S?]O1S?!'R8$Q?^!#\K8Q!sL%!'BS$Q?!,PG%!0xn6!sz%`O2S?!&4:8Q1T!st&!/f?%?b!#\_-!1'x7!s{%c!w:'!1'x63]!0}{3?!0S=%?`!uK5!1'x7!t5%!#\w$Q?!#\u-!1'x8!tB-!1'x7!tb6!1'x5!tD%!'+v%?e!#]o,!1'x8!tD1e!sFBf!sFBg!sFBh!uLHi!uL:!#nl$Q?f!uL/!{e%k!sY8!#Mt'!sZ$!#`&D!1'x8!tq7!%Bf,!1%s6!t~%gO3S?!#co$Q?!0s^CQ!sV%!-;f%?iQ!{Y1!#RI6!sY&!&zs%?!&zs3Q?!-2M:!u'84!1'3@34O4S?!,/5;!|$$!#a3<!1'36!t@$!#Rg1!}h84O!1'0%?!$ZL<Q?!,,-13^!tW:}!tWF?!$Xh<!t74!#P=;!1&s6!yd$3S?!,O}2?!,O}'!1&s8!zD%O2!s$SepB01!#@T%2i2i6g_strm!s6$ii2j5g_msg!s5$ji2k5g_err!s5$ki2l6g_seek!s6$li2m6g_skip!s6$mi2n7g_reset!s7$ni2o:!t,$ategy!s:$oi2p7g_level!s7$pi2q6g_pas!s[%qi2r5g_eof!s5$ri2s7g_star!sF%si2t7g_again!s7$ti2u5g_how!s5$ui2v6g_jun!tt%vi2w8g_direc!sh%wi2x5g_ou!s5%xi2y4g_!st&yi2z6g_wan!sD%zi2{6g_siz!vW%{i2|!t}$t!#>}$|i2}4g_fd!s4$}i2~6g_mod!sT%~i303g_xpB0130i31!v^$l!uQ$31f!1A=RHi321gn300011320101H113113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12if3f!{X$!1pO3!#\$5f4!#[}5f5!#[z5f6f7!#ZD&ei332H!yC$33i342Ha!s2$!#C1$!zQ'351!sI%5i361!sH%6i371!yF$!#LF$32o").
Qed.

(** [in] with next[size - 1] = 0 stored, as the part before the window [ain, ain + sz), the window (its last byte
    the NUL), and the part after. *)
Lemma vp_in_before : forall (m : mem) (inp : Z) (data : list Z) ain sz,
  0 <= ain -> 1 <= sz -> ain + sz <= zlen data ->
  u8arr bsegs m inp (gz_bytes (lset1 data (ain + sz - 1) 0)) ->
  u8arr bsegs m inp (gz_bytes (firstn (Z.to_nat ain) data))
  /\ u8arr bsegs m (inp + ain) (gz_bytes (lsub data ain (sz - 1) ++ [0]))
  /\ u8arr bsegs m (inp + ain + sz) (gz_bytes (skipn (Z.to_nat (ain + sz)) data)).
Proof.
  intros m inp data ain sz H1 H2 H3 Hin.
  assert (Z3 : zlen (lset1 data (ain + sz - 1) 0) = zlen data) by (apply zlen_lset1_c3; lia).
  rewrite (split3_c3 (lset1 data (ain + sz - 1) 0) ain sz) in Hin by lia.
  rewrite !gz_bytes_app_c3 in Hin. apply u8arr_app_c3 in Hin. destruct Hin as [HinA Hin].
  apply u8arr_app_c3 in Hin. destruct Hin as [HW HinC].
  rewrite firstn_lset1_far_c3 in HinA by (unfold zlen in *; lia).
  rewrite gz_bytes_length_c3, length_firstn in HW.
  replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat ain) (length (lset1 data (ain + sz - 1) 0)))) with (inp + ain) in HW
    by (unfold zlen in *; lia).
  rewrite (lsub_lset1_last_c3 data ain sz 0) in HW by lia.
  rewrite gz_bytes_length_c3, length_firstn, gz_bytes_length_c3 in HinC.
  rewrite skipn_lset1_far_c3 in HinC by (unfold zlen in *; lia).
  assert (L2 : Z.of_nat (length (lsub (lset1 data (ain + sz - 1) 0) ain sz)) = sz).
  { pose proof (zlen_lsub_c3 (lset1 data (ain + sz - 1) 0) ain sz ltac:(lia) ltac:(lia) ltac:(lia)) as E.
    unfold zlen in E. exact E. }
  replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat ain) (length (lset1 data (ain + sz - 1) 0))) +
           Z.of_nat (length (lsub (lset1 data (ain + sz - 1) 0) ain sz)))
    with (inp + ain + sz) in HinC by (rewrite L2; unfold zlen in *; lia).
  split; [exact HinA|]. split; [exact HW| exact HinC].
Qed.

(** ... and [in] after vsnprintf wrote the window: the model's bytes. *)
Lemma vp_in_after : forall (m : mem) (inp : Z) (data X : list Z) ain sz,
  0 <= ain -> 1 <= sz -> ain + sz <= zlen data -> 1 <= zlen X <= sz ->
  u8arr bsegs m inp (gz_bytes (firstn (Z.to_nat ain) data)) ->
  u8arr bsegs m (inp + ain) (gz_bytes (lput (lsub data ain (sz - 1) ++ [0]) 0 X)) ->
  u8arr bsegs m (inp + ain + sz) (gz_bytes (skipn (Z.to_nat (ain + sz)) data)) ->
  u8arr bsegs m inp (gz_bytes (lput (lset1 (lset1 data (ain + sz - 1) 0) ain 0) ain X)).
Proof.
  intros m inp data X ain sz H1 H2 H3 H4 HinA HW HinC.
  rewrite (inb2_split_c3 data X ain sz) by lia.
  assert (LW : zlen (lsub data ain (sz - 1) ++ [0]) = sz).
  { rewrite zlen_app_c3, zlen_lsub_c3 by lia. change (zlen [0]) with 1. lia. }
  rewrite (gz_bytes_app_c3 (firstn (Z.to_nat ain) data)), (gz_bytes_app_c3 (lput (lsub data ain (sz - 1) ++ [0]) 0 X)).
  apply (proj2 (u8arr_app_c3 bsegs _ _ _ _)). split; [exact HinA|].
  rewrite gz_bytes_length_c3, length_firstn.
  replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat ain) (length data))) with (inp + ain) by (unfold zlen in *; lia).
  apply (proj2 (u8arr_app_c3 bsegs _ _ _ _)). split; [exact HW|].
  rewrite gz_bytes_length_c3.
  replace (inp + ain + Z.of_nat (length (lput (lsub data ain (sz - 1) ++ [0]) 0 X))) with (inp + ain + sz);
    [exact HinC|].
  pose proof (zlen_lput_c3 (lsub data ain (sz - 1) ++ [0]) X 0 ltac:(lia) ltac:(lia)) as E. unfold zlen in E, LW. lia.
Qed.

(** vsnprintf's caller buffers at its call (memory [m1], runtime [Σc]), from gzvprintf's entry's: the window (given),
    the format (a literal row's when static, else on the stack above the va area), the "%s" strings (at or above
    sp, by [vargs]) (the 1.3.1 text's). *)
Lemma vp_bs : forall (Σ0 Σc : rts RT) (m m1 : mem) (sp : word) (Fm VA D n : Z) (fmt : list Z) (slots : list word)
    (args : list gz_arg),
  ART RT Σ0 m -> ART RT Σc m1 -> rt_sp0 RT Σc = rt_sp0 RT Σ0 -> rt_vsh RT Σc = rt_vsh RT Σ0 ->
  rt_sp0 RT Σ0 - STACK_WIN <= bv_unsigned sp ->
  IcptSnB.fmt_inA bsegs m Fm VA fmt -> GzPrintf.vargs bsegs m (bv_unsigned sp) VA slots args ->
  (IcptSnB.fmt_atA bsegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k) ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ0 B n)
    ((Fm, zlen fmt + 1) :: IcptSnB.str_bufs slots args) ->
  (0 < n -> acc bsegs m1 D n /\ rng_class RT Σc D n) ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m1 B n /\ rng_class RT Σc B n)
    ((D, n) :: (Fm, zlen fmt + 1) :: IcptSnB.str_bufs slots args).
Proof.
  intros Σ0 Σc m m1 sp Fm VA D n fmt slots args HART0 HART1 Esp0 Evsh Hsp Hfmt Hva Hlit HBs HD.
  constructor; [exact HD|].
  pose proof Hva as (_ & HVA & Hok).
  assert (Hstr : Forall (fun '(B, _) => bv_unsigned sp <= B) (IcptSnB.str_bufs slots args)).
  { clear - Hok. revert slots Hok. induction args as [|a args IH]; intros slots Hok.
    - destruct slots; constructor.
    - destruct slots as [|w slots]; [cbn in Hok; contradiction|].
      cbn in Hok. destruct Hok as [Ha Hrest].
      destruct a as [v|b|str]; cbn [IcptSnB.str_bufs]; [exact (IH slots Hrest)| exact (IH slots Hrest)|].
      constructor; [| exact (IH slots Hrest)].
      cbn in Ha. destruct Ha as (slack & _ & _ & _ & Hle). exact Hle. }
  destruct Hfmt as [Hat | (Hb & Hc & Hlo & Hvf & Hhi & Hp)].
  - (* a static format, inside a literal row *)
    destruct (Hlit Hat) as (L & k & HinL & HL1 & HL2).
    pose proof Hat as (_ & _ & HF1 & HF2 & _).
    constructor.
    + intros Hn. split.
      * pose proof (af_acc_lits RT AF Σc m1 HART1) as HL. rewrite Forall_forall in HL.
        specialize (HL _ HinL). cbn [fst snd] in HL.
        intros i Hi. destruct (HL (Fm - L + i) ltac:(lia)) as (b & Hb & Hok').
        exists b. replace (L + (Fm - L + i)) with (Fm + i) in Hb, Hok' by lia. split; assumption.
      * right; right; right. unfold GzPrintf.FMT_LO, GzPrintf.FMT_HI in *. unfold SEGTOP_A. lia.
    + exact (bs_stack_after RT AF Σ0 Σc m m1 (bv_unsigned sp) _ HART0 HART1 Esp0 Evsh Hsp Hstr
               (Forall_inv_tail HBs)).
  - (* a format on the stack, at or above the va area *)
    apply (bs_stack_after RT AF Σ0 Σc m m1 (bv_unsigned sp) _ HART0 HART1 Esp0 Evsh Hsp);
      [constructor; [cbn; lia| exact Hstr]| exact HBs].
Qed.

(** The format and the va_list, at or above sp, in memory unchanged there ([vargs_agree_c3] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC3/PGzVprintf.v). *)
Lemma vp_vargs_keep : forall (m m' : mem) sp sp' VA slots args,
  GzPrintf.vargs bsegs m sp VA slots args -> (forall x : word, sp <= bv_unsigned x -> m' x = m x) -> sp' <= sp ->
  GzPrintf.vargs bsegs m' sp' VA slots args.
Proof.
  intros m m' sp sp' VA slots args (BY & HVA & HA) Hab Hsp. split; [|split; [lia|]].
  - eapply bytes_at_agree; [exact BY|]. intros x Hx. apply Hab. lia.
  - clear BY. revert slots HA. induction args as [|a args IH]; intros slots HA; [exact I|].
    destruct slots as [|w slots]; [destruct HA|]. destruct HA as [H1 H2]. split; [|apply IH; exact H2].
    destruct a as [v|b|str]; cbn in H1 |- *; try exact H1.
    destruct H1 as (slack & BS & HF & PAD & HSP). exists slack. split; [|split; [exact HF|split; [exact PAD|lia]]].
    eapply bytes_at_agree; [exact BS|]. intros x Hx. apply Hab. lia.
Qed.

Lemma vp_fmt_keep : forall (m m' : mem) Fm VA fmt sp, IcptSnB.fmt_inA bsegs m Fm VA fmt -> sp <= VA ->
  (forall x : word, sp <= bv_unsigned x -> m' x = m x) -> IcptSnB.fmt_inA bsegs m' Fm VA fmt.
Proof.
  intros m m' Fm VA fmt sp [H | (B & HF & H1 & H2 & H3 & H4)] Hsp Hab; [left; exact H| right].
  split; [| exact (conj HF (conj H1 (conj H2 (conj H3 H4))))].
  eapply bytes_at_agree; [exact B|]. intros x Hx. apply Hab. lia.
Qed.

(** The model from the formatting on (GzWrite.gzvprintf's lines after the first vacate's error tests). *)
Definition vp_body (gv : G) (fmt : list Z) (args : list gz_arg) : M St (option G * Z) :=
  let g2 := if s_ain (g_strm gv) =? 0 then set_src (SrcIn 0) gv else gv in
  let nx := in_off g2 + s_ain (g_strm g2) in
  let sz := g_size g2 in
  let inb1 := lset1 (lset1 (b_data (g_in g2)) (nx + sz - 1) 0) nx 0 in
  let '(inb2, len) :=
    match gvsnprintf gops fmt args with
    | None => (inb1, -1)
    | Some out => (lput inb1 nx (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]), zlen out)
    end in
  let g3 := set_inb inb2 g2 in
  if (len =? 0) || (len <? 0) || (len >=? sz) || negb (lget inb2 (nx + sz - 1) =? 0) then
    gret gops (Some g3, 0)
  else vp_tail14 (set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3)) len.

(** ... at a writing handle of the API (its pending input from the start of [in]) and a text [out]. *)
Lemma vp_body_eq : forall (gv : G) (fmt : list Z) (args : list gz_arg) (out : list Z),
  gvsnprintf gops fmt args = Some out -> src_ok gv -> (s_ain (g_strm gv) <> 0 -> in_off gv = 0) ->
  vp_body gv fmt args
  = (if (zlen out =? 0) || (zlen out <? 0) || (zlen out >=? g_size gv)
        || negb (lget (lput (lset1 (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0)
                                   (s_ain (g_strm gv)) 0) (s_ain (g_strm gv))
                            (firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out ++ [0]))
                      (s_ain (g_strm gv) + g_size gv - 1) =? 0)
     then gret gops (Some (set_inb (lput (lset1 (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0)
                                               (s_ain (g_strm gv)) 0) (s_ain (g_strm gv))
                                        (firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out ++ [0]))
                             (set_src (SrcIn 0) gv)), 0)
     else vp_tail14 (set_pos (x_pos (g_x gv) + zlen out)
                       (set_ain (s_ain (g_strm gv) + zlen out)
                          (set_inb (lput (lset1 (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0)
                                               (s_ain (g_strm gv)) 0) (s_ain (g_strm gv))
                                        (firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out ++ [0]))
                             (set_src (SrcIn 0) gv)))) (zlen out)).
Proof.
  intros gv fmt args out E Hs Ho. destruct (vp_g2_eq gv Hs Ho) as [E2 _]. unfold vp_g2 in E2.
  unfold vp_body. rewrite E. cbv zeta. rewrite E2. reflexivity.
Qed.

(** vsnprintf's interceptor by its contract (IcptSnA's [vsn_callA]), its stack within gzvprintf's. *)
Variable vsn_stkA : Z.
Hypothesis Hvsn_stk : 128 + vsn_stkA <= stack_of FGzvprintf.
Hypothesis HVSN : IcptSnB.vsn_callA addr env frame cl_live cl_frames RT nstep gops vsn_stkA.

(** From [VP_F] (the first vacate done, its error tests passed; the handle [gv], buffers allocated, no seek
    pending): next_in = in when nothing is pending, next[size - 1] = 0, vsnprintf by [vsn_callA], the length tests,
    the two stores, then [vp_vac].  The handle's [gz_rel] is opened once here: the walks know next_in's value, which
    [gz_fields] does not pin while no input is pending. *)
Lemma vp_from_f : forall (CP : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 gv : G)
    (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z) (Fm VA : Z)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (rr t0 t1 t2 a0 a1 a2 a3 a4 a7 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzvprintf <= FRAMES_MAX)%nat ->
  CP <= rt_credit RT Σ ->
  gz_room (Some g0) GzPrintf.SN_TEXT_MAX ->
  IcptSnB.fmt_inA bsegs m Fm VA fmt -> GzPrintf.vargs bsegs m (bv_unsigned sp) VA slots args ->
  IcptSnB.vsn_placeA Fm VA fmt slots args ->
  (IcptSnB.fmt_atA bsegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k) ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n)
    ((Fm, zlen fmt + 1) :: IcptSnB.str_bufs slots args) ->
  gvsnprintf gops fmt args = Some out -> IcptSnB.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  VPI 0 Σ Σc c s st m mm lo sp tp g0 gv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  g_size gv <> 0 -> gz_skp gv = 0 ->
  rt_credit RT Σ - CP + (gz_PhiN C KC phi gv + (C + KC) * zlen out) <= rt_credit RT Σc ->
  Z.of_nat (length (rt_live RT Σc)) <= LIVE_MAX ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz ((addr (g_self g0) + 120) ≫ 3 + SHB))
                 (wz (addr (g_self g0))) a0 a1 a2 a3 a4 (wz (addr (g_self g0) + 144)) x11 a7
                 (wz VA) (wz Fm) (wz 1) (wz (addr (g_self g0) + 40)) (wz (addr (g_self g0) + 136))
                 (wz (addr (g_self g0) + 48)) (wz (addr (g_self g0) + 120)) (wz SHB)
                 (wz ((addr (g_self g0) + 40) ≫ 3 + SHB)) (wz ((addr (g_self g0) + 136) ≫ 3 + SHB)) t3 t4 t5 t6)
            F (wz VP_F) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (vp_body gv fmt args) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP Σ Σc c s st m mm lo g0 gv fmt args slots out Fm VA PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
         s11 rr t0 t1 t2 a0 a1 a2 a3 a4 a7 x11 t3 t4 t5 t6 F fc
         Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsz Hskp CR LVM LV
         Hfc HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & (j0 & j1 & j2 & FR1)
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Henv as (Henv0 & _).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo128 : lo + 128 <= bv_unsigned sp) by (clear - Hlo Hstk_rt; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -128) mod 16 = 0).
  { replace (bv_unsigned sp + -128) with (bv_unsigned sp + (-8) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  assert (LOWc : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact Hsp0).
  assert (Hmwv : g_mode gv = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct (Hapi1 gv eq_refl) as (Hsrcv & Hwav & _).
  destruct (Hwav Hmwv) as (Hfreshv & Hroomv & Hsinv & Hmsgv & Houtv & Hflatv & Hszwv).
  rewrite (vp_body_eq gv fmt args out Hgv Hsrcv Hflatv).
  pose proof Hgzf1 as Hgc. destruct Hgc as [[Hfile Hrel] Hok]. cbn in Hfile.
  destruct (Hok gv eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (Hout0 : 0 <= zlen out) by (unfold zlen; lia).
  assert (PhiNn : 0 <= gz_PhiN C KC phi gv).
  { pose proof (gz_phi_nonneg phi Hphi gv) as P1. pose proof (gz_ind_range gv) as P2. unfold gz_PhiN.
    clear - P1 P2 HC HKC Hain. nia. }
  assert (OLn : 0 <= (C + KC) * zlen out) by (apply Z.mul_nonneg_nonneg; [clear - HC HKC; lia| exact Hout0]).
  remember (addr (g_self g0)) as A eqn:EA.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Hfile in Xl. exact Xl. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & HAseg).
  pose proof (af_sp0_range RT AF Σc mm ART1) as SP0Rc.
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  rewrite <- Hfile in HA8.
  assert (HAlo : A + 248 <= lo) by (clear - HAe LOWc; lia).
  assert (HAh : A + 248 < 2 ^ 47) by (clear - HAe SP0Rc; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfld & Hmem & Hz & Hdisj & Hrng).
  unfold GZ_OFF_STRM in Hzs.
  pose proof Hfld as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
  destruct (Q1 Hsz) as (qin & Epin & Einp).
  assert (Hdl : zlen (b_data (g_in gv)) = 2 * g_size gv) by (rewrite (Hinlen Hsz), Hmwv; reflexivity).
  assert (Hinr : 0 < inp /\ inp + 2 * g_size gv < 2 ^ 63).
  { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ gv qin Hsz Epin) in R.
    cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
    rewrite <- Einp, Hdl in R. lia. }
  assert (Hsep_in : A + 248 <= inp \/ inp + 2 * g_size gv <= A).
  { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gv qin Hsz Epin) in D.
    cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
    rewrite <- Hfile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
  assert (Eow : owned (Some gv)
                = (g_self gv, GZ_STATE_SIZE) :: (qin, zlen (b_data (g_in gv))) :: zf_rest dblocks iblocks gv).
  { change (owned (Some gv)) with ((g_self gv, GZ_STATE_SIZE) :: gz_owned dblocks iblocks gv).
    rewrite (zf_owned_split _ _ gv qin Hsz Epin). reflexivity. }
  assert (INP : In (inp, zlen (b_data (g_in gv))) (rt_live RT Σc)).
  { pose proof Hlive1 as L. rewrite Eow in L. pose proof (Forall_inv (Forall_inv_tail L)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Einp in Xl. exact Xl. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INP) as (_ & HPe & HPseg).
  assert (Hin_b : In (A, A + 248) (fp_of addr (owned (Some gv)))).
  { rewrite Eow. cbn [fp_of map fst snd]. left. rewrite <- Hfile. reflexivity. }
  assert (Hin_c : In (inp, inp + zlen (b_data (g_in gv))) (fp_of addr (owned (Some gv)))).
  { rewrite Eow. cbn [fp_of map fst snd]. right; left. rewrite <- Einp. reflexivity. }
  assert (Eni : s_ain (g_strm gv) <> 0 -> ni = inp).
  { intros Ha. destruct Hsinv as [off Eoff]. pose proof (Q7 Ha) as E7. rewrite Eoff in E7.
    pose proof (Hflatv Ha) as Eio. unfold in_off in Eio. rewrite Eoff in Eio. lia. }
  assert (Hav : 0 <= s_ain (g_strm gv) <= g_size gv).
  { destruct (Z.eq_dec (s_ain (g_strm gv)) 0) as [E|E]; [clear - E Hsize; lia|].
    pose proof (Hroomv Hsz E) as R. rewrite (Hflatv E) in R. clear - R Hain. lia. }
  assert (Hsz31 : 0 < g_size gv < 2 ^ 31) by (clear - Hsize Hsz; lia).
  assert (Hsz1 : 1 <= g_size gv) by (clear - Hsz31; lia).
  assert (Hfit2 : s_ain (g_strm gv) + g_size gv <= zlen (b_data (g_in gv))) by (clear - Hav Hdl; lia).
  assert (HPh : inp + zlen (b_data (g_in gv)) < 2 ^ 47) by (clear - HPe SP0Rc; unfold USTACK_TOP, STACK_WIN in *; lia).
  assert (HPlo : inp + zlen (b_data (g_in gv)) <= lo) by (clear - HPe LOWc; lia).
  (* the walk to VP_N: next_in = in when nothing is pending *)
  apply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
           (fun ms => exists (m1 : mem) (b1 : word),
              ms = MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz ((A + 120) ≫ 3 + SHB)) (wz A)
                           (wz (s_ain (g_strm gv))) b1 a2 a3 a4
                           (wz (A + 144)) x11 a7 (wz VA) (wz Fm) (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 40))
                           (wz (A + 136)) (wz (A + 48)) (wz (A + 120)) (wz SHB)
                           (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 136) ≫ 3 + SHB)) t3 t4 t5 t6)
                      F (wz VP_N) fc None m1 (seg_rom bsegs)
              /\ rw_cells bsegs m1 A (head_cells addr gv nxt inp outp start skip how eof past rst pad0 pad1)
              /\ rw_cells bsegs m1 (A + 136) (zs_head inp (s_ain (g_strm gv)) ti no ao to p1 p2)
              /\ munch [(A + 136, A + 144)] mm m1 /\ wmono bsegs mm m1 /\ mem_inv bsegs m1)
           cf Hms HA).
  { intros ms <-. destruct (Z.eq_dec (s_ain (g_strm gv)) 0) as [E0|E0].
    - rewrite E0 in Hzs |- *.
      eapply (evt_mono bsegs);
        [ eapply (vp_w9z RT AF A) with (lo := lo);
            first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact LOWc | exact INA | exact Hhead | exact Hzs
                  | exact MI1]
        | intros ms' (m1 & b1 & -> & G1 & Z1 & MU1 & WM1 & MI1'); exists m1, b1;
          split; [reflexivity|]; split; [exact G1|]; split; [exact Z1|]; split; [exact MU1|];
          split; [exact WM1| exact MI1'] ].
    - eapply (evt_mono bsegs);
        [ eapply (vp_w9p RT AF A) with (ni := ni) (ai := s_ain (g_strm gv));
            first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact Hzs | exact MI1
                  | (clear - Hain E0; lia)]
        | intros ms' ->; exists mm, a1; split; [reflexivity|]; split; [exact Hhead|];
          split; [rewrite <- (Eni E0); exact Hzs|]; split; [apply munch_refl|]; split; [apply wmono_refl| exact MI1] ]. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (m1 & b1 & -> & GH1 & ZS1 & MU1 & WM1 & MI1') & HA2).
  clear HA2x.
  assert (ARTm1 : ART RT Σc m1).
  { apply (ART_of_munch RT AF Σc mm m1 _ lo ART1 LOWc MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros y Hy. right; right; left. exists A, 248.
    split; [exact INA| clear - Hy; lia]. }
  (* [in] at m1, around the byte next[size - 1] *)
  pose proof Hmem as (Hinm & _). specialize (Hinm Hsz).
  assert (Hin1 : u8arr bsegs m1 inp (gz_bytes (b_data (g_in gv)))).
  { eapply u8arr_transport; [exact Hinm| exact MU1| exact WM1|]. unfold gz_bytes. rewrite length_map.
    cbn [disjoint_from]. clear - Hsep_in Hdl. unfold zlen in Hdl. split; [lia| exact I]. }
  pose (Ab := inp + s_ain (g_strm gv) + (g_size gv - 1)).
  assert (EAb : Ab = inp + s_ain (g_strm gv) + (g_size gv - 1)) by reflexivity. clearbody Ab.
  assert (Hk : 0 <= s_ain (g_strm gv) + g_size gv - 1 < zlen (b_data (g_in gv))) by (clear - Hav Hsz31 Hdl; lia).
  destruct (vp_inb_split m1 inp (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) Hk Hin1) as (HinA1 & HB1 & HinC1).
  replace (inp + (s_ain (g_strm gv) + g_size gv - 1)) with Ab in HB1, HinC1 by (clear - EAb; lia).
  assert (HAbr : inp <= Ab < inp + zlen (b_data (g_in gv))) by (clear - EAb Hav Hsz31 Hdl; lia).
  destruct (vp_shadow Σc m1 inp (zlen (b_data (g_in gv))) Ab ARTm1 INP HAbr ltac:(clear - HAbr Hinr; lia))
    as (bsh & HBsh & SBsh).
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ c2 Hms HA2).
  { intros ms <-.
    eapply (vp_w9v RT AF A) with (seek := g_seek gv) (lo := lo) (Bi := inp) (N := zlen (b_data (g_in gv))) (Ab := Ab)
                                 (b := bsh);
      first [exact HAp0 | exact HA8 | exact HAh | exact ARTm1 | exact LOWc | exact INA | exact INP | exact GH1 | exact ZS1
            | exact HBsh | exact SBsh | exact HB1 | exact MI1' | exact EAb | exact HAbr | exact Hsz31
            | (clear - Hain; lia) | (clear - Hinr; lia) | (clear - HAbr HPh; lia)
            | (clear - HAbr Hsep_in Hdl; lia)]. }
  intros c3 HA3x.
  destruct (ASTA_unpack RT Σc _ _ c3 HA3x) as (ms3 & (m2 & w4x & w5x & w6x & -> & GH2 & ZS2 & RB2 & MU2 & WM2 & MI2) & HA3).
  clear HA3x.
  (* the two stores as one change of memory since VP_F *)
  assert (MU02 : munch [(A + 136, A + 144); (Ab, Ab + 1)] mm m2).
  { eapply munch_trans.
    - eapply munch_weaken; [| exact MU1]. intros y Hy. cbn [outside] in Hy |- *. tauto.
    - eapply munch_weaken; [| exact MU2]. intros y Hy. cbn [outside] in Hy |- *. tauto. }
  assert (WM02 : wmono bsegs mm m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
  assert (ART2 : ART RT Σc m2).
  { apply (ART_of_munch RT AF Σc m1 m2 _ lo ARTm1 LOWc MU2 WM2).
    apply wclient_cons; [| apply wclient_nil]. intros y Hy. right; right; left. exists inp, (zlen (b_data (g_in gv))).
    split; [exact INP| clear - Hy HAbr; lia]. }
  assert (MUo2 : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some gv))) mm m2).
  { eapply munch_weaken; [| exact MU02]. intros y Hy. cbn [outside] in Hy. destruct Hy as [_ Ho].
    pose proof (outside_mem _ _ _ _ Hin_b Ho) as O1. pose proof (outside_mem _ _ _ _ Hin_c Ho) as O2.
    cbn [outside]. clear - O1 O2 HAbr. split; [lia| split; [lia| exact I]]. }
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { eapply (rw_cells_transport bsegs _ mm m2); [exact FR1| exact MU02| exact WM02|].
    unfold vp_frame. cbn [cells_size csize Nat.add disjoint_from].
    clear - HAlo HPlo HAbr Hlo128. split; [lia| split; [lia| exact I]]. }
  unfold vp_frame in FR1.
  pose proof (stk_of_rw_cells bsegs _ _ _ FR1) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 128) with 128 in Hsfr. replace (bv_unsigned sp + -128 + 128) with (bv_unsigned sp) in Hsfr by lia.
  destruct (vp_keep c s st m mm m2 lo sp tp (owned (Some g0)) (owned (Some gv)) Henv0 Henv1 Hfr1 Hsfr Hlo128 Hsp63 MUo2
              WM02 MI2) as [Henv2 Hfr2].
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite Esp in STK2.
  assert (Hec2 : errno_cellA m2).
  { apply (errno_munch mm m2 _ Hec1 MU02 WM02). cbn [disjoint_from].
    clear - HAseg HPseg HAbr. unfold TP_A, SEGTOP_A in *. split; [lia| split; [lia| exact I]]. }
  (* [in] at m2: next[size - 1] = 0 stored; the window *)
  assert (HinA2 : u8arr bsegs m2 inp (gz_bytes (firstn (Z.to_nat (s_ain (g_strm gv) + g_size gv - 1)) (b_data (g_in gv))))).
  { eapply u8arr_transport; [exact HinA1| exact MU2| exact WM2|]. unfold gz_bytes. rewrite length_map, length_firstn.
    cbn [disjoint_from]. clear - EAb Hk. unfold zlen in *. split; [lia| exact I]. }
  assert (HinC2 : u8arr bsegs m2 (Ab + 1)
                    (gz_bytes (skipn (Z.to_nat (s_ain (g_strm gv) + g_size gv - 1 + 1)) (b_data (g_in gv))))).
  { eapply u8arr_transport; [exact HinC1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (Hin2 : u8arr bsegs m2 inp (gz_bytes (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0))).
  { apply (vp_inb_join m2 inp (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) Hk HinA2).
    - replace (inp + (s_ain (g_strm gv) + g_size gv - 1)) with Ab by (clear - EAb; lia). exact RB2.
    - replace (inp + (s_ain (g_strm gv) + g_size gv - 1) + 1) with (Ab + 1) by (clear - EAb; lia). exact HinC2. }
  destruct (vp_in_before m2 inp (b_data (g_in gv)) (s_ain (g_strm gv)) (g_size gv) (proj1 Hav) Hsz1 Hfit2 Hin2)
    as (HinF2 & HW2 & HinS2).
  (* vsnprintf's contract at this call: the window [in + avail_in, + size), what it keeps *)
  set (Kx := (A, A + GZ_STATE_SIZE) :: fp_of addr (zf_rest dblocks iblocks gv)
             ++ [(inp, inp + s_ain (g_strm gv));
                 (inp + s_ain (g_strm gv) + g_size gv, inp + 2 * g_size gv)]).
  assert (LW : zlen (lsub (b_data (g_in gv)) (s_ain (g_strm gv)) (g_size gv - 1) ++ [0]) = g_size gv).
  { rewrite zlen_app_c3, zlen_lsub_c3 by (clear - Hav Hsz31 Hdl; lia). change (zlen [0]) with 1. lia. }
  assert (HinO : exists p k, In (p, k) (owned (Some gv)) /\ addr p <= inp + s_ain (g_strm gv)
                             /\ inp + s_ain (g_strm gv) + g_size gv <= addr p + k).
  { exists qin, (zlen (b_data (g_in gv))). split; [rewrite Eow; right; left; reflexivity|]. rewrite <- Einp.
    clear - Hav Hdl. lia. }
  assert (DJ : disj_all [(inp + s_ain (g_strm gv), inp + s_ain (g_strm gv) + g_size gv)] Kx).
  { unfold disj_all, Kx. apply Forall_cons.
    { cbn [disjoint_from fst snd]. unfold GZ_STATE_SIZE. clear - Hsep_in Hav Hsz31. split; [lia | exact I]. }
    apply Forall_app. split.
    - apply Forall_forall. intros iv Hiv.
      pose proof (zf_rest_sep _ _ _ gv qin iv Hsz Epin Hdisj Hiv) as D. cbn [disjoint_from] in D |- *.
      rewrite <- Einp in D. clear - D Hav Hdl. split; [lia| exact I].
    - apply Forall_cons; [cbn [disjoint_from fst snd]; clear - Hav Hsz31; split; [lia | exact I] |].
      apply Forall_cons; [cbn [disjoint_from fst snd]; clear - Hav Hsz31; split; [lia | exact I] |].
      apply Forall_nil. }
  assert (KO : Forall (fun iv => exists p k, In (p, k) (owned (Some gv)) /\ addr p <= fst iv
                                             /\ snd iv <= addr p + k) Kx).
  { unfold Kx. apply Forall_cons.
    - exists (g_self gv), GZ_STATE_SIZE. split; [rewrite Eow; left; reflexivity|]. cbn [fst snd]. rewrite <- Hfile. lia.
    - apply Forall_app. split.
      + apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as ([p k] & <- & Hin).
        exists p, k. split; [| cbn [fst snd]; lia]. rewrite Eow. right. right. exact Hin.
      + apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]];
          exists qin, (zlen (b_data (g_in gv)));
          (split; [rewrite Eow; right; left; reflexivity|]); cbn [fst snd]; rewrite <- Einp; clear - Hav Hdl Hsz31; lia. }
  pose proof (HVSN (owned (Some gv)) (inp + s_ain (g_strm gv)) (g_size gv) Fm VA
                (lsub (b_data (g_in gv)) (s_ain (g_strm gv)) (g_size gv - 1) ++ [0]) fmt slots args out Kx
                ltac:(clear - Hsz31; lia) LW Hgv Hol Hsh Hpl HinO DJ KO) as HV.
  rewrite gret_mret in HV. unfold call_contract_A in HV.
  assert (AB2 : forall x : word, bv_unsigned sp <= bv_unsigned x -> m2 x = m x).
  { intros x Hx. eapply Labove; [exact Hfr2| exact Hx|]. unfold ERRNO_IV. cbn [outside]. split; [| exact I].
    clear - Hx HTPl Hlo128. unfold TP_A in *. lia. }
  eapply (implMA_pure_seq nstep Hnobs out st).
  { refine (HV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c st lo Σc (pin PMc mo0) c3
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA3).
    - exact (conj Henv2 (conj Htp (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))).
    - split; [exact HW2|]. split; [reflexivity|]. split; [reflexivity|].
      pose proof Hva as (_ & HVA & _).
      split; [exact (vp_fmt_keep m m2 Fm VA fmt (bv_unsigned sp) Hfmt HVA AB2)|].
      split; [reflexivity|]. split; [reflexivity|].
      exact (vp_vargs_keep m m2 (bv_unsigned sp) (bv_unsigned (wz (bv_unsigned sp + -128))) VA slots args Hva AB2
               ltac:(rewrite Esp; lia)).
    - apply (vp_bs Σ Σc m m2 sp Fm VA _ _ fmt slots args HART ART2 SP1 VS1 ltac:(clear - Hsp0 Hlo128; lia) Hfmt Hva
               Hlit HBs).
      intros _. split.
      + pose proof (af_acc_live RT AF Σc m2 _ _ ART2 INP) as (_ & Hacc).
        apply (acc_sub bsegs m2 inp (zlen (b_data (g_in gv)))); [exact Hacc | clear - Hav; lia | clear - Hav Hdl; lia].
      + left. exists inp, (zlen (b_data (g_in gv))). split; [exact INP| clear - Hav Hdl; lia].
    - rewrite Esp. clear - Hlo Hvsn_stk. lia.
    - rewrite Esp. exact E16.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfdo).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART2.
    - split; [rewrite Esp; exact STK2|]. split; [exact LOWc|].
      split; [rewrite Esp; unfold RT_STACK; clear - Hlo Hstk_rt; lia|]. split; [rewrite Esp; clear - Htop; lia|].
      rewrite Esp. exact E16.
    - rewrite Esp, (rt_ceil_vsh RT Σ Σc VS1). clear - Hceil. lia.
    - rewrite FRS1. clear - Hfk. lia.
    - clear - CR Hcr PhiNn OLn. lia.
    - change (Z.of_nat 0) with 0. clear - LVM. lia. }
  (* vsnprintf's return: the model's handle [g3] at the new memory *)
  intros c4 (Σ' & HA4 & Hfr' & Hcr' & Hsp0' & Hvsh' & Hlv' & Hlk').
  destruct (asta_eq RT Σ' _ _ c4 HA4) as (ms4 & (Hpost & Haft) & HA4e). clear HA4.
  destruct Hpost as (u0 & u1 & u2 & b0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & F3 & fc3 & m3 &
                     -> & Hfc3 & (Henv3 & _ & Hlive3 & Hcl3 & Hcf3 & Hbd3) & Hfr23 & Hkp3 & (Ea0 & HW3)).
  destruct Haft as (ART3 & MI3 & STK3). rewrite Esp in STK3. cbn [ms_mem] in ART3, MI3, STK3.
  rewrite gzw_wz in Ea0. subst b0.
  replace (ret_pc (wz VP_RV)) with (wz VP_RV) in HA4e by (symmetry; apply ret_pc_even; unfold VP_RV; lia).
  set (X := firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out ++ [0]) in *.
  set (inb2 := lput (lset1 (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0) (s_ain (g_strm gv)) 0)
                 (s_ain (g_strm gv)) X) in *.
  set (g3 := set_inb inb2 (set_src (SrcIn 0) gv)) in *.
  assert (LXf : zlen (firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out) = Z.min (zlen out) (g_size gv - 1))
    by (apply zlen_firstn_c3; clear - Hout0 Hsz1; lia).
  assert (LX : zlen X = Z.min (zlen out) (g_size gv - 1) + 1).
  { unfold X. rewrite zlen_app_c3, LXf. change (zlen [0]) with 1. reflexivity. }
  assert (LX1 : 1 <= zlen X <= g_size gv) by (clear - LX Hout0 Hsz1; lia).
  assert (Zinb : zlen inb2 = zlen (b_data (g_in gv))).
  { assert (Z5 : zlen (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0) = zlen (b_data (g_in gv)))
      by (apply zlen_lset1_c3; exact Hk).
    assert (Z4 : zlen (lset1 (lset1 (b_data (g_in gv)) (s_ain (g_strm gv) + g_size gv - 1) 0) (s_ain (g_strm gv)) 0)
                 = zlen (b_data (g_in gv))) by (rewrite zlen_lset1_c3 by (clear - Z5 Hav Hsz31 Hdl; lia); exact Z5).
    unfold inb2. rewrite zlen_lput_c3 by (clear - Z4 LX1 Hav Hdl; lia). exact Z4. }
  assert (HinF3 : u8arr bsegs m3 inp (gz_bytes (firstn (Z.to_nat (s_ain (g_strm gv))) (b_data (g_in gv))))).
  { apply (u8arr_agree bsegs m2 m3 _ _ HinF2).
    eapply keeps_agree_iv; [exact Hkp3| unfold Kx; right; apply in_or_app; right; left; reflexivity
                           | cbn [fst snd]; lia|].
    cbn [fst snd]. rewrite gz_bytes_length_c3, length_firstn. clear - Hav Hdl. unfold zlen in *. lia. }
  assert (HinS3 : u8arr bsegs m3 (inp + s_ain (g_strm gv) + g_size gv)
                    (gz_bytes (skipn (Z.to_nat (s_ain (g_strm gv) + g_size gv)) (b_data (g_in gv))))).
  { apply (u8arr_agree bsegs m2 m3 _ _ HinS2).
    eapply keeps_agree_iv; [exact Hkp3| unfold Kx; right; apply in_or_app; right; right; left; reflexivity
                           | cbn [fst snd]; lia|].
    cbn [fst snd]. rewrite gz_bytes_length_c3, length_skipn. clear - Hav Hdl Hsz31. unfold zlen in *. lia. }
  pose proof (vp_in_after m3 inp (b_data (g_in gv)) X (s_ain (g_strm gv)) (g_size gv) (proj1 Hav) Hsz1 Hfit2 LX1
                HinF3 HW3 HinS3) as Hin3.
  (* the state block, kept *)
  assert (Hblk : agree_on m2 m3 A GZ_STATE_SIZE).
  { eapply keeps_agree_iv; [exact Hkp3| unfold Kx; left; reflexivity| cbn [fst snd]; lia| cbn [fst snd]; lia]. }
  pose proof GH2 as GH2u. unfold head_cells, gz_head in GH2u.
  pose proof ZS2 as ZS2u. unfold zs_head in ZS2u.
  pose proof (rw_cells_agree bsegs m2 m3 _ _ GH2u
                ltac:(intros x Hx; apply Hblk; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as GH3.
  pose proof (rw_cells_agree bsegs m2 m3 _ _ ZS2u
                ltac:(intros x Hx; apply Hblk; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as ZS3.
  assert (K02 : keeps bsegs (zf_rest_ivs addr dblocks iblocks gv) mm m2).
  { eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WM02].
    eapply munch_weaken; [| exact MU02]. intros y Hy. cbn [outside] in Hy |- *.
    rewrite <- Hfile, <- Einp in Hy. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hy. destruct Hy as (Hy1 & Hy2 & _).
    clear - Hy1 Hy2 HAbr. split; [lia| split; [lia| exact I]]. }
  assert (K23 : keeps bsegs (zf_rest_ivs addr dblocks iblocks gv) m2 m3).
  { eapply keeps_sub; [exact Hkp3|]. apply not_outside_sub. unfold zf_rest_ivs. apply Forall_cons.
    - exists (A, A + GZ_STATE_SIZE). split; [unfold Kx; left; reflexivity|].
      cbn [fst snd]. rewrite <- Hfile. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB. lia.
    - apply Forall_forall. intros iv Hiv. exists iv. split; [| lia]. unfold Kx. right. apply in_or_app. left.
      exact Hiv. }
  pose proof (keeps_trans bsegs _ _ _ _ K02 K23) as K03.
  assert (Hf3 : gz_fields addr g3 inp outp nxt start skip inp no how eof past rst ao).
  { refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8
              (gv_f9 g3 inp eq_refl Hsz ltac:(unfold zlen; lia)))))))))). intros _. change (inp = inp + 0). lia. }
  assert (Hrel3 : GzRel.gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 (addr (g_self gv)) g3).
  { eapply (gz_rel_zin bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
             mm m3 gv g3 nxt inp outp start skip ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
             nxt start skip no how eof past rst ao).
    - exact Hsz.
    - exact Hfld.
    - exact Hmem.
    - rewrite <- Hfile. exact Hz.
    - exact Hdisj.
    - exact Hrng.
    - exact K03.
    - rewrite <- Hfile. exact GH3.
    - rewrite <- Hfile. unfold GZ_OFF_STRM. exact ZS3.
    - exact Hf3.
    - exact Hin3.
    - intros _. exists 0. split; [reflexivity|]. split; [lia|].
      change (0 + s_ain (g_strm gv) <= zlen inb2). rewrite Zinb. clear - Hav Hdl. lia.
    - reflexivity.
    - reflexivity.
    - exact Zinb.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  assert (Hgok3 : gz_ok g3) by exact (vp_ok_inb _ inb2 (gv_ok_src gv (SrcIn 0) Hgok) Zinb).
  assert (Hgzf3 : gzf st m3 A (Some g3)).
  { split; [split; [exact Hfile| rewrite Hfile; exact Hrel3]|].
    intros g' E. injection E as <-. split; [exact Hgok3| split; [exact Hnz| exact Hhi]]. }
  assert (EO3 : owned (Some g3) = owned (Some gv)) by exact (vp_owned_inb (set_src (SrcIn 0) gv) inb2 Zinb).
  assert (Hfr3 : frame c s st m m3 sp ERRNO_IV).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr2 (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hfr23 ltac:(rewrite Esp; lia)
                                          (fun _ _ => I))). }
  assert (FR3 : rw_cells bsegs m3 (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m2 m3 _ _ FR2). intros y Hy. eapply Labove; [exact Hfr23| rewrite Esp; lia| exact I]. }
  pose proof (vp_errno_frame _ _ _ _ _ _ Hfr23 Hec2) as Hec3.
  assert (Hapi3 : api_ok (Some g3)).
  { apply api_of_wA; [exact Hmwv| exact Hfreshv| exact Hmsgv| exact Houtv| intros _; exists 0; reflexivity
                     | intros Hs Ha; pose proof (Hroomv Hs Ha) as R; rewrite (Hflatv Ha) in R; exact R
                     | intros _; reflexivity| exists 0; reflexivity| exact Hszwv]. }
  assert (HW3v : VPI 0 Σ Σ' c s st m m3 lo sp tp g0 g3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  { unfold VPI, VPG. rewrite <- EA, EO3.
    split; [exact (conj Henv3 (conj Htp (conj Hlive3 (conj Hcl3 (conj Hcf3 Hbd3)))))|].
    split; [exact Hfr3|]. split; [exact Hgzf3|]. split; [exact ART3|]. split; [exact MI3|]. split; [exact STK3|].
    split; [exists j0, j1, j2; exact FR3|].
    split; [rewrite Hfr'; exact FRS1|]. split; [rewrite Hsp0'; exact SP1|]. split; [rewrite Hvsh'; exact VS1|].
    split; [exact (live_keep_trans _ _ _ _ _ _ _ LK1 Hlk')|].
    split; [exact Hapi3|]. split; [exact Emd1|]. split; [exact Hmw0|]. split; [exact Efd1|].
    split; [exact Hu1|]. split; [exact Hx1|]. split; [exact Hwr1|].
    split; [| exact Hec3].
    intros Hq0 gq Eq Hm. injection Eq as <-. exact (Hszk1 Hq0 gv eq_refl Hm). }
  assert (INA3 : In (A, 248) (rt_live RT Σ')).
  { rewrite Forall_forall in Hlive3. pose proof (Hlive3 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Hfile in Xl. exact Xl. }
  assert (LOW3 : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite Hsp0'; exact LOWc).
  assert (CR3 : rt_credit RT Σ - CP + (gz_PhiN C KC phi gv + (C + KC) * zlen out) <= rt_credit RT Σ')
    by (clear - CR Hcr'; lia).
  assert (LV3 : (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat) by (clear - LV Hlv'; lia).
  assert (CRb3 : rt_credit RT Σ - CP + cr_backo C KC phi (Some g3) <= rt_credit RT Σ').
  { rewrite (cr_backo_write C KC phi g3 Hmwv). rewrite <- (cr_backN_skp0 C KC phi g3 Hskp).
    change (cr_backN C KC phi g3) with (gz_PhiN C KC phi gv). clear - CR3 OLn. lia. }
  assert (HU0 : 0 <= 0 <= GzPrintf.SN_TEXT_MAX) by (unfold GzPrintf.SN_TEXT_MAX; lia).
  assert (Hv0 : - 2 ^ 63 <= 0 < 2 ^ 63) by lia.
  (* the window's last byte: the text's NUL when it fills the window, else the NUL stored first *)
  assert (Elast : zlen out < g_size gv -> lget inb2 (s_ain (g_strm gv) + g_size gv - 1) = 0).
  { intros Hl.
    assert (Einb : inb2 = firstn (Z.to_nat (s_ain (g_strm gv))) (b_data (g_in gv))
                          ++ lput (lsub (b_data (g_in gv)) (s_ain (g_strm gv)) (g_size gv - 1) ++ [0]) 0 X
                          ++ skipn (Z.to_nat (s_ain (g_strm gv) + g_size gv)) (b_data (g_in gv)))
      by (unfold inb2; apply inb2_split_c3; [exact (proj1 Hav)| exact Hsz1| exact Hfit2| exact LX1]).
    rewrite Einb. rewrite lget_app_r_c3 by (rewrite zlen_firstn_c3 by (clear - Hav Hdl; lia); clear - Hsz1; lia).
    rewrite zlen_firstn_c3 by (clear - Hav Hdl; lia).
    replace (s_ain (g_strm gv) + g_size gv - 1 - s_ain (g_strm gv)) with (g_size gv - 1) by lia.
    rewrite lget_app_l_c3 by (rewrite zlen_lput_c3 by (clear - LW LX1; lia); clear - LW Hsz1; lia).
    apply win_last_c3; [exact LW | exact Hsz1 | | exact (proj2 LX1) | ].
    + pose proof (lget_last_c3 (lsub (b_data (g_in gv)) (s_ain (g_strm gv)) (g_size gv - 1)) 0) as E.
      rewrite (zlen_lsub_c3 (b_data (g_in gv)) (s_ain (g_strm gv)) (g_size gv - 1) (proj1 Hav)
                 ltac:(clear - Hsz1; lia) ltac:(clear - Hfit2; lia)) in E. exact E.
    + intros EX. unfold X.
      transitivity (lget (firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out ++ [0])
                         (zlen (firstn (Z.to_nat (Z.min (zlen out) (g_size gv - 1))) out))).
      * f_equal. clear - LXf LX EX. lia.
      * apply lget_last_c3. }
  destruct (Z.eq_dec (zlen out) 0) as [L0|L0].
  - (* nothing printed: 0 *)
    replace ((zlen out =? 0) || (zlen out <? 0) || (zlen out >=? g_size gv)
             || negb (lget inb2 (s_ain (g_strm gv) + g_size gv - 1) =? 0)) with true
      by (symmetry; rewrite (proj2 (Z.eqb_eq _ _) L0); reflexivity).
    rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model c4) _ _ c4 mat_stable_true
              (asta_pin RT Σ' _ _ c4 HA4e)).
    { intros ms <-. rewrite L0. eapply (vp_w10z A); first [exact HAp0 | exact HA8 | exact HAh | exact MI3]. }
    intros c5 HA5x. destruct (ASTA_unpack RT Σ' _ _ c5 HA5x) as (ms5 & -> & HA5). clear HA5x.
    subst A.
    eapply (vp_finish CP 0 0 Σ Σ' c s st m m3 lo g0 g3 (fun _ => True) (cfg_model c4) c5);
      [exact mat_stable_true| exact Henv0| exact HW3v| exact HU0| exact Hv0| exact CRb3| exact LV3| exact Hfc3
      | exact Hlo128| exact Hsp63| exact HA5].
  - destruct (Z_lt_le_dec (zlen out) (g_size gv)) as [Hl|Hbig].
    + (* the text fit: avail_in += len, x.pos += len, the second vacate *)
      replace ((zlen out =? 0) || (zlen out <? 0) || (zlen out >=? g_size gv)
               || negb (lget inb2 (s_ain (g_strm gv) + g_size gv - 1) =? 0)) with false
        by (symmetry; rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.ltb_ge _ _) Hout0), Z.geb_leb,
              (proj2 (Z.leb_gt _ _) Hl), (Elast Hl); reflexivity).
      set (g4 := set_pos (x_pos (g_x gv) + zlen out) (set_ain (s_ain (g_strm gv) + zlen out) g3)).
      assert (Hlen31 : 0 < zlen out < 2 ^ 31) by (clear - L0 Hout0 Hl Hsz31; lia).
      assert (INP3 : In (inp, zlen (b_data (g_in gv))) (rt_live RT Σ')).
      { pose proof Hlive3 as L. cbv beta in L. rewrite Eow in L.
        pose proof (Forall_inv (Forall_inv_tail L)) as Xl. cbn [fst snd] in Xl. rewrite <- Einp in Xl. exact Xl. }
      destruct (vp_shadow Σ' m3 inp (zlen (b_data (g_in gv))) Ab ART3 INP3 HAbr ltac:(clear - HAbr Hinr; lia))
        as (bs3 & HBs3 & SBs3).
      assert (Hk3 : 0 <= s_ain (g_strm gv) + g_size gv - 1 < zlen inb2) by (rewrite Zinb; exact Hk).
      destruct (vp_inb_split m3 inp inb2 (s_ain (g_strm gv) + g_size gv - 1) Hk3 Hin3) as (_ & HB3 & _).
      rewrite (Elast Hl) in HB3.
      replace (inp + (s_ain (g_strm gv) + g_size gv - 1)) with Ab in HB3 by (clear - EAb; lia).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model c4) _ _ c4 mat_stable_true
                (asta_pin RT Σ' _ _ c4 HA4e)).
      { intros ms <-.
        eapply (vp_w10a RT AF A) with (seek := g_seek gv) (Ab := Ab) (b := bs3);
          first [exact HAp0 | exact HA8 | exact HAh | exact ART3 | exact INA3 | exact GH3 | exact HBs3 | exact SBs3
                | exact HB3 | exact MI3 | exact EAb | exact Hlen31 | exact Hsz31 | exact Hl
                | (clear - Hinr Hav; lia) | (clear - HAbr HPh; lia)]. }
      intros c5 HA5x. destruct (ASTA_unpack RT Σ' _ _ c5 HA5x) as (ms5 & (b1' & b2' & ->) & HA5). clear HA5x.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model c4) _ _ c5 mat_stable_true HA5).
      { intros ms <-.
        eapply (vp_w11 RT AF A) with (seek := g_seek gv) (lo := lo);
          first [exact HAp0 | exact HA8 | exact HAh | exact ART3 | exact LOW3 | exact INA3 | exact GH3 | exact ZS3
                | exact MI3 | exact Hlen31
                | (clear - Hav Hsz31; lia)
                | (clear - Hpos; unfold POS_MAX in Hpos; lia)
                | (pose proof (Hroom g0 eq_refl) as Hr0; unfold gz_used, gz_skp in *;
                   clear - Hr0 Hu1 Hskp Hol; unfold POS_MAX in *; destruct (g_seek g0 =? 0), (g_seek gv =? 0); lia)]. }
      intros c6 HA6x.
      destruct (ASTA_unpack RT Σ' _ _ c6 HA6x) as (ms6 & (m4 & b1'' & b2x & b3x & -> & GH4 & ZS4 & MU4 & WM4 & MI4) & HA6).
      clear HA6x.
      (* the handle [g4] at the new memory, and the invariant with the slack [len] *)
      assert (ART4 : ART RT Σ' m4).
      { apply (ART_of_munch RT AF Σ' m3 m4 _ lo ART3 LOW3 MU4 WM4).
        apply wclient_cons; [| apply wclient_nil]. intros y Hy. right; right; left. exists A, 248.
        split; [exact INA3| clear - Hy; lia]. }
      assert (MUo4 : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g3))) m3 m4).
      { rewrite EO3. eapply munch_weaken; [| exact MU4]. intros y Hy. cbn [outside] in Hy. destruct Hy as [_ Ho].
        pose proof (outside_mem _ _ _ _ Hin_b Ho) as O1. cbn [outside]. clear - O1. split; [lia| exact I]. }
      assert (FR4 : rw_cells bsegs m4 (bv_unsigned sp + -128)
                      (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
      { eapply (rw_cells_transport bsegs _ m3 m4); [exact FR3| exact MU4| exact WM4|].
        unfold vp_frame. cbn [cells_size csize Nat.add disjoint_from]. clear - HAlo Hlo128. split; [lia| exact I]. }
      assert (K34 : keeps bsegs (zf_rest_ivs addr dblocks iblocks gv) m3 m4).
      { eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WM4].
        eapply munch_weaken; [| exact MU4]. intros y Hy. cbn [outside] in Hy |- *.
        rewrite <- Hfile in Hy. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hy. destruct Hy as (Hy1 & _).
        clear - Hy1. split; [lia| exact I]. }
      pose proof (keeps_trans bsegs _ _ _ _ K03 K34) as K04.
      assert (Hin4 : u8arr bsegs m4 inp (gz_bytes inb2)).
      { eapply u8arr_transport; [exact Hin3| exact MU4| exact WM4|]. unfold gz_bytes. rewrite length_map.
        cbn [disjoint_from]. pose proof Zinb as Zi. clear - Hsep_in Hdl Zi. unfold zlen in *. split; [lia| exact I]. }
      assert (Hf4 : gz_fields addr g4 inp outp nxt start skip inp no how eof past rst ao).
      { refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8
                  (gv_f9 g4 inp eq_refl Hsz ltac:(unfold zlen; lia)))))))))). intros _. change (inp = inp + 0). lia. }
      assert (Hrel4 : GzRel.gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m4 (addr (g_self gv)) g4).
      { eapply (gz_rel_zin bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
                 mm m4 gv g4 nxt inp outp start skip ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
                 nxt start skip no how eof past rst ao).
        - exact Hsz.
        - exact Hfld.
        - exact Hmem.
        - rewrite <- Hfile. exact Hz.
        - exact Hdisj.
        - exact Hrng.
        - exact K04.
        - rewrite <- Hfile. exact GH4.
        - rewrite <- Hfile. unfold GZ_OFF_STRM. exact ZS4.
        - exact Hf4.
        - exact Hin4.
        - intros _. exists 0. split; [reflexivity|]. split; [lia|].
          change (0 + (s_ain (g_strm gv) + zlen out) <= zlen inb2). rewrite Zinb. clear - Hav Hdl Hl. lia.
        - reflexivity.
        - reflexivity.
        - exact Zinb.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hxp4 : - POS_MAX <= x_pos (g_x gv) + zlen out <= POS_MAX).
      { pose proof (Hroom g0 eq_refl) as Hr0. unfold gz_used, gz_skp in *.
        clear - Hr0 Hu1 Hskp Hol Hpos Hout0. unfold POS_MAX in *.
        destruct (g_seek g0 =? 0), (g_seek gv =? 0); lia. }
      assert (Hgok4 : gz_ok g4).
      { exact (vp_ok_cp (set_src (SrcIn 0) gv) inb2 (s_ain (g_strm gv) + zlen out) (x_pos (g_x gv) + zlen out)
                 (gv_ok_src gv (SrcIn 0) Hgok) Zinb ltac:(clear - Hav Hsz31 Hlen31; lia) Hxp4). }
      assert (Hgzf4 : gzf st m4 A (Some g4)).
      { split; [split; [exact Hfile| rewrite Hfile; exact Hrel4]|].
        intros g' E. injection E as <-. split; [exact Hgok4| split; [exact Hnz| exact Hhi]]. }
      assert (Hwp4 : vp_wpart g4).
      { split; [split; [intros E; exfalso; exact (Hsz E)| exact (proj2 Hfreshv)]|].
        split; [exact Hmsgv|]. split; [exact Houtv|]. split; [intros _; exists 0; reflexivity|].
        split; [exists 0; reflexivity|]. split; [exact Hszwv| intros _; reflexivity]. }
      assert (HW4 : VPG (vp_wpart g4) (zlen out) Σ Σ' c s st m m4 lo sp tp g0 g4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
      { subst A.
        apply (vp_step (api_ok (Some g3)) (vp_wpart g4) 0 (zlen out) Σ Σ' c s st m m3 m4 lo sp tp g0 g3 g4 ra s0 s1 s2
                 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j1 j2 Henv0 HW3v Hlo128 Hsp63 HTPl MUo4 WM4 MI4 ART4 FR4 eq_refl Hgzf4
                 Hwp4 eq_refl eq_refl).
        - unfold gz_used in Hu1 |- *. change (x_pos (g_x g4)) with (x_pos (g_x gv) + zlen out).
          change (g_seek g4) with (g_seek gv). change (g_skip g4) with (g_skip gv).
          clear - Hu1. destruct (g_seek gv =? 0); lia.
        - change (x_pos (g_x g0) <= x_pos (g_x gv) + zlen out). clear - Hx1 Hout0. lia.
        - apply (sz_keep_trans _ _ _ Hszk1).
          apply sz_keep_of; [reflexivity| intros _; reflexivity| intros E; exfalso; exact (Hsz E)|].
          change (x_pos (g_x gv) <= x_pos (g_x gv) + zlen out). clear - Hout0. lia. }
      assert (CR4 : rt_credit RT Σ - CP + cr_compN C KC phi g4 <= rt_credit RT Σ').
      { assert (Ei : gz_ind g4 = 1).
        { unfold gz_ind. change (s_ain (g_strm g4)) with (s_ain (g_strm gv) + zlen out).
          destruct (Z.eqb_spec (s_ain (g_strm gv) + zlen out) 0) as [E|E]; [clear - E Hav Hlen31; lia| reflexivity]. }
        pose proof (gz_ind_range gv) as P2.
        unfold cr_compN, gz_PhiN in CR3 |- *. rewrite Ei.
        change (gz_phi phi g4) with (gz_phi phi gv). change (s_ain (g_strm g4)) with (s_ain (g_strm gv) + zlen out).
        clear - CR3 P2 HC HKC Hlen31. nia. }
      subst A.
      eapply (vp_vac CP (zlen out) Σ Σ' c s st m m4 lo g0 g4 (fun _ => True) (cfg_model c4) c6);
        [exact fdfs_only_true| exact mat_stable_true| exact Henv| exact HART| exact Hcall| exact Hlo| exact Hsp
        | exact Hceil| exact Hfk| exact Hcr| exact HW4| (clear - Hlen31 Hol; lia)| exact Hsz
        | (change (s_ain (g_strm gv) + zlen out <> 0); clear - Hav Hlen31; lia)
        | (change (s_ain (g_strm gv) + zlen out < 2 ^ 31); clear - Hav Hl Hszwv Hwant Hsz; lia)
        | exact Hskp| exact CR4| (clear - LVM Hlv'; lia)| exact LV3| exact Hfc3| exact HA6].
    + (* the text did not fit: 0 *)
      replace ((zlen out =? 0) || (zlen out <? 0) || (zlen out >=? g_size gv)
               || negb (lget inb2 (s_ain (g_strm gv) + g_size gv - 1) =? 0)) with true
        by (symmetry; rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.ltb_ge _ _) Hout0),
              (proj2 (Z.geb_le _ _) Hbig); reflexivity).
      rewrite gret_mret.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model c4) _ _ c4 mat_stable_true
                (asta_pin RT Σ' _ _ c4 HA4e)).
      { intros ms <-.
        eapply (vp_w10b RT AF A) with (seek := g_seek gv);
          first [exact HAp0 | exact HA8 | exact HAh | exact ART3 | exact INA3 | exact GH3 | exact MI3 | exact Hsz31
                | exact Hbig | (clear - L0 Hout0 Hol; unfold GzPrintf.SN_TEXT_MAX in Hol; lia)]. }
      intros c5 HA5x. destruct (ASTA_unpack RT Σ' _ _ c5 HA5x) as (ms5 & (b1' & ->) & HA5). clear HA5x.
      subst A.
      eapply (vp_finish CP 0 0 Σ Σ' c s st m m3 lo g0 g3 (fun _ => True) (cfg_model c4) c5);
        [exact mat_stable_true| exact Henv0| exact HW3v| exact HU0| exact Hv0| exact CRb3| exact LV3| exact Hfc3
        | exact Hlo128| exact Hsp63| exact HA5].
Qed.

(** The model after the first vacate (its result [gv], its flag [vr]): the stalled-write arm, the error test, the
    formatting. *)
Definition vp_after (gv : G) (vr : bool) (fmt : list Z) (args : list gz_arg) : M St (option G * Z) :=
  if negb (g_err gv =? Z_OK) && vr && negb (g_again gv =? 0) then
    gbind gops (gz_error gops gv Z_BUF_ERROR (Some msg_stalled_printf)) (fun gb => gret gops (Some gb, g_err gb))
  else if negb (g_err gv =? Z_OK) && (g_again gv =? 0) then gret gops (Some gv, g_err gv)
  else vp_body gv fmt args.

(** From the error test [VP_E] after the first vacate (the flag false): an error with no EAGAIN pending returns
    the handle's err; otherwise [vp_from_f]. *)
Lemma vp_from_e : forall (CP : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 gv : G)
    (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z) (Fm VA : Z)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (rr t0 t1 t2 a0 a1 a2 a3 a4 a7 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzvprintf <= FRAMES_MAX)%nat ->
  CP <= rt_credit RT Σ ->
  gz_room (Some g0) GzPrintf.SN_TEXT_MAX ->
  IcptSnB.fmt_inA bsegs m Fm VA fmt -> GzPrintf.vargs bsegs m (bv_unsigned sp) VA slots args ->
  IcptSnB.vsn_placeA Fm VA fmt slots args ->
  (IcptSnB.fmt_atA bsegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k) ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n)
    ((Fm, zlen fmt + 1) :: IcptSnB.str_bufs slots args) ->
  gvsnprintf gops fmt args = Some out -> IcptSnB.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  VPI 0 Σ Σc c s st m mm lo sp tp g0 gv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  g_size gv <> 0 -> gz_skp gv = 0 ->
  rt_credit RT Σ - CP + (gz_PhiN C KC phi gv + (C + KC) * zlen out) <= rt_credit RT Σc ->
  Z.of_nat (length (rt_live RT Σc)) <= LIVE_MAX ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz ((addr (g_self g0) + 120) ≫ 3 + SHB))
                 (wz (addr (g_self g0))) a0 a1 a2 a3 a4 (wz (addr (g_self g0) + 144)) x11 a7
                 (wz VA) (wz Fm) (wz 1) (wz (addr (g_self g0) + 40)) (wz (addr (g_self g0) + 136))
                 (wz (addr (g_self g0) + 48)) (wz (addr (g_self g0) + 120)) (wz SHB)
                 (wz ((addr (g_self g0) + 40) ≫ 3 + SHB)) (wz ((addr (g_self g0) + 136) ≫ 3 + SHB)) t3 t4 t5 t6)
            F (wz VP_E) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (vp_after gv false fmt args) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP Σ Σc c s st m mm lo g0 gv fmt args slots out Fm VA PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
         s11 rr t0 t1 t2 a0 a1 a2 a3 a4 a7 x11 t3 t4 t5 t6 F fc
         Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsz Hskp CR LVM LV
         Hfc HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & _
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Henv as (Henv0 & _).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt.
  assert (Hlo128 : lo + 128 <= bv_unsigned sp) by (clear - Hlo Hstk_rt; lia).
  assert (Hmwv : g_mode gv = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  pose proof Hgzf1 as Hgc. destruct Hgc as [[Hfile Hrel] Hok]. cbn in Hfile.
  destruct (Hok gv eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (OLn : 0 <= (C + KC) * zlen out) by (apply Z.mul_nonneg_nonneg; [clear - HC HKC; lia| unfold zlen; lia]).
  assert (INA : In (addr (g_self g0), 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Hfile in Xl. exact Xl. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & _).
  pose proof (af_sp0_range RT AF Σc mm ART1) as SP0R.
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  rewrite <- Hfile in HA8.
  assert (HAh : addr (g_self g0) + 248 < 2 ^ 47) by (clear - HAe SP0R; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _).
  destruct (vp_pads gv mm _ nxt inp outp start skip how eof past rst pad0 pad1 Hhead) as (LP0 & LP1 & HAG).
  unfold vp_after. rewrite Bool.andb_false_r. change (false && negb (g_again gv =? 0)) with false. cbv iota.
  destruct (negb (g_err gv =? Z_OK) && (g_again gv =? 0)) eqn:Eb.
  - (* an error and no EAGAIN pending: the handle's err *)
    apply andb_true_iff in Eb as [E1 E2]. apply negb_true_iff, Z.eqb_neq in E1. apply Z.eqb_eq in E2.
    rewrite E2 in HAG. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w8x RT AF (addr (g_self g0)));
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact LP0 | exact LP1
              | exact HAG | exact MI1 | exact E1 | (clear - Herr; unfold in_int in Herr; lia)]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (a1x & a2x & ->) & HA2). clear HA2x.
    eapply (vp_finish CP 0 (g_err gv) Σ Σc c s st m mm lo g0 gv PMc mo0 c2);
      [exact Hms| exact Henv0| exact HW| (unfold GzPrintf.SN_TEXT_MAX; lia)| (clear - Herr; unfold in_int in Herr; lia)
      | | exact LV| exact Hfc| exact Hlo128| exact Hsp63| exact HA2].
    rewrite (cr_backo_write C KC phi gv Hmwv). rewrite <- (cr_backN_skp0 C KC phi gv Hskp). unfold cr_backN.
    clear - CR OLn. lia.
  - (* no error, or an error with EAGAIN pending: the formatting *)
    assert (HN : g_err gv = 0 \/ g_again gv <> 0).
    { apply andb_false_iff in Eb as [E|E].
      - left. apply negb_false_iff, Z.eqb_eq in E. exact E.
      - right. apply Z.eqb_neq in E. exact E. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w8f RT AF (addr (g_self g0)));
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact LP0 | exact LP1
              | exact HAG | exact MI1 | exact HN | (clear - Herr; unfold in_int in Herr; lia)
              | (clear - Hagain; unfold in_int in Hagain; lia)]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (a0x & a1x & a2x & ->) & HA2). clear HA2x.
    exact (vp_from_f CP Σ Σc c s st m mm lo g0 gv fmt args slots out Fm VA PMc mo0 c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 rr t0 t1 t2 a0x a1x a2x a3 a4 a7 x11 t3 t4 t5 t6 F fc Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk
             Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsz Hskp CR LVM LV Hfc HA2).
Qed.

(** The invariant after the walk spilled into gzvprintf's own frame (its three slots at sp - 128 .. sp - 104). *)
Lemma vp_spill : forall (U : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm m1 : mem) (lo : Z) (sp tp : word)
    (g0 g1 : G) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (k0 k1 k2 : list byte),
  env c s m (owned (Some g0)) sp tp lo ->
  VPI U Σ Σc c s st m mm lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  lo + 128 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> TP_A < lo -> rt_sp0 RT Σc - STACK_WIN <= lo ->
  munch [(bv_unsigned sp + -128, bv_unsigned sp + -104)] mm m1 -> wmono bsegs mm m1 -> mem_inv bsegs m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -128) (vp_frame k0 k1 k2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  VPI U Σ Σc c s st m m1 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Proof.
  intros U Σ Σc c s st m mm m1 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 k0 k1 k2
         Henv0 HW Hlo128 Htop HTP LOWc MU WM MI' FR'.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & _
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & _).
  assert (ART' : ART RT Σc m1).
  { apply (ART_of_munch RT AF Σc mm m1 _ lo ART1 LOWc MU WM).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  assert (Hk0 : keeps bsegs (fp_of addr (owned (Some g1))) mm m1).
  { apply (disj_all_keeps bsegs _ _ mm m1 MU WM). unfold disj_all. apply Forall_forall. intros iv Hiv.
    unfold fp_of in Hiv. apply in_map_iff in Hiv as ([p k] & <- & Hin). rewrite Forall_forall in Hlive1.
    pose proof (Hlive1 _ Hin) as Hl. cbn [fst snd] in Hl |- *.
    pose proof (af_live_range RT AF Σc mm _ _ ART1 Hl) as (_ & He & _). cbn [disjoint_from].
    clear - He LOWc Hlo128. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g1))) mm m1).
  { eapply munch_weaken; [| exact MU]. intros y Hy. cbn [outside] in Hy. destruct Hy as [Hy _].
    cbn [outside]. clear - Hy Hlo128. split; [lia| exact I]. }
  exact (vp_step (api_ok (Some g1)) (api_ok (Some g1)) U U Σ Σc c s st m mm m1 lo sp tp g0 g1 g1 ra s0 s1 s2 s3 s4 s5 s6
           s7 s8 s9 s10 s11 k0 k1 k2 Henv0 HW Hlo128 Hsp63 HTP MUo WM MI' ART' FR' eq_refl
           (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st mm m1 _ g1 Hgzf1 Hsrc1 Hk0)
           Hapi1 eq_refl eq_refl Hu1 Hx1 Hszk1).
Qed.

(** gz_comp by its contract once the buffers exist (GzWriteContractsB), for the inlined first vacate. *)
Variable pc_of : gz_fn -> Z.
Hypothesis Hpcc : pc_of FGz_comp = VP_GC.
Hypothesis Hstk_c : 128 + stack_of FGz_comp <= stack_of FGzvprintf.
Hypothesis HCOMP2 : gz_comp_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.

(** The model from the first vacate on. *)
Definition vp_mid (g1 : G) (fmt : list Z) (args : list gz_arg) : M St (option G * Z) :=
  gbind gops (gz_vacate gops gfuel g1) (fun x => let '(gv, vr) := x in vp_after gv vr fmt args).

(** From [VP_V] (the buffers allocated, no seek pending; the handle [g1]): the inlined first vacate (nothing to
    vacate, or gz_comp by [HCOMP2] and next_in = in), then [vp_from_e].  The credit holds gz_comp's [KC]. *)
Lemma vp_from_v : forall (CP : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 g1 : G)
    (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z) (Fm VA : Z)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x6 x7 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzvprintf <= FRAMES_MAX)%nat ->
  CP <= rt_credit RT Σ ->
  gz_room (Some g0) GzPrintf.SN_TEXT_MAX ->
  IcptSnB.fmt_inA bsegs m Fm VA fmt -> GzPrintf.vargs bsegs m (bv_unsigned sp) VA slots args ->
  IcptSnB.vsn_placeA Fm VA fmt slots args ->
  (IcptSnB.fmt_atA bsegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k) ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n)
    ((Fm, zlen fmt + 1) :: IcptSnB.str_bufs slots args) ->
  gvsnprintf gops fmt args = Some out -> IcptSnB.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  VPI 0 Σ Σc c s st m mm lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  g_size g1 <> 0 -> gz_skp g1 = 0 ->
  rt_credit RT Σ - CP + (gz_PhiN C KC phi g1 + KC + (C + KC) * zlen out) <= rt_credit RT Σc ->
  Z.of_nat (length (rt_live RT Σc)) <= LIVE_MAX ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz ((addr (g_self g0) + 120) ≫ 3 + SHB))
                 (wz (addr (g_self g0))) a0 a1 a2 a3 a4 a5 a6 a7 (wz VA) (wz Fm) x4 (wz (addr (g_self g0) + 40)) x6 x7
                 (wz (addr (g_self g0) + 120)) (wz SHB) (wz ((addr (g_self g0) + 40) ≫ 3 + SHB)) x11
                 t3 t4 t5 t6)
            F (wz VP_V) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (vp_mid g1 fmt args) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP Σ Σc c s st m mm lo g0 g1 fmt args slots out Fm VA PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
         s11 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x6 x7 x11 t3 t4 t5 t6 F fc
         Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsz Hskp CR LVM LV
         Hfc HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & (j0 & j1 & j2 & FR1)
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Henv as (Henv0 & _).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo128 : lo + 128 <= bv_unsigned sp) by (clear - Hlo Hstk_rt; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -128) mod 16 = 0).
  { replace (bv_unsigned sp + -128) with (bv_unsigned sp + (-8) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  assert (LOWc : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact Hsp0).
  assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
  destruct (Hwa1 Hmw1) as (Hfresh1 & Hroom1 & Hsin1 & Hmsg1 & Hout1 & Hflat1 & Hszw1).
  pose proof Hgzf1 as Hgc. destruct Hgc as [[Hfile Hrel] Hok]. cbn in Hfile.
  destruct (Hok g1 eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (OLn : 0 <= (C + KC) * zlen out) by (apply Z.mul_nonneg_nonneg; [clear - HC HKC; lia| unfold zlen; lia]).
  assert (Ecn : cr_compN C KC phi g1 <= gz_PhiN C KC phi g1 + KC).
  { pose proof (gz_ind_range g1) as P2. unfold cr_compN. clear - P2 HKC. nia. }
  assert (CRe : rt_credit RT Σ - CP + (gz_PhiN C KC phi g1 + (C + KC) * zlen out) <= rt_credit RT Σc)
    by (clear - CR HKC; lia).
  remember (addr (g_self g0)) as A eqn:EA.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Hfile in Xl. exact Xl. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & HAseg).
  pose proof (af_sp0_range RT AF Σc mm ART1) as SP0Rc.
  pose proof (af_sp0_win RT AF Σc mm ART1) as SPWc.
  assert (Hlo7 : 0x7fff7f800000 <= lo) by (clear - LOWc SPWc; unfold STACK_WIN in *; lia).
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  rewrite <- Hfile in HA8.
  assert (HAlo : A + 248 <= lo) by (clear - HAe LOWc; lia).
  assert (HAh : A + 248 < 2 ^ 47) by (clear - HAe SP0Rc; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfld & Hmem & Hz & Hdisj & Hrng).
  unfold GZ_OFF_STRM in Hzs.
  pose proof Hfld as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
  destruct (Q1 Hsz) as (qin & Epin & Einp).
  assert (Hdl : zlen (b_data (g_in g1)) = 2 * g_size g1) by (rewrite (Hinlen Hsz), Hmw1; reflexivity).
  assert (Hinr : 0 < inp /\ inp + 2 * g_size g1 < 2 ^ 63).
  { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ g1 qin Hsz Epin) in R.
    cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
    rewrite <- Einp, Hdl in R. lia. }
  destruct Hsin1 as [off Eoff].
  assert (Eio : in_off g1 = off) by (unfold in_off; rewrite Eoff; reflexivity).
  pose proof (proj1 (Q9 Hmw1) Hsz) as N9. rewrite Eoff in N9.
  unfold vp_mid, gz_vacate. rewrite !gbind_mbind. rewrite Eio.
  destruct (Z.leb_spec (off + s_ain (g_strm g1)) (g_size g1)) as [Hle|Hgt]; cbv iota.
  - (* nothing to vacate *)
    rewrite gret_mret. apply (implMA_mret_bind nstep obsF). cbv beta iota.
    apply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
             (fun ms => exists (m1 : mem) (b0 b1 b2 b3 b11 : word),
                ms = MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz ((A + 120) ≫ 3 + SHB)) (wz A) b0 b1 b2 b3
                             b11 (wz (A + 144)) a6 a7 (wz VA) (wz Fm) (wz 1) (wz (A + 40))
                             (wz (A + 136)) (wz (A + 48)) (wz (A + 120)) (wz SHB)
                             (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 136) ≫ 3 + SHB)) t3 t4 t5 t6)
                        F (wz VP_E) fc None m1 (seg_rom bsegs)
                /\ VPI 0 Σ Σc c s st m m1 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
             cf Hms HA).
    { intros ms <-. destruct N9 as [[Eni Hoff]|(Eni & Eoff0 & Eain0)].
      - eapply (evt_mono bsegs);
          [ eapply (vp_w6n RT AF A) with (seek := g_seek g1) (lo := lo) (ni := ni) (ai := s_ain (g_strm g1));
              first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact LOWc | exact INA | exact FR1 | exact Hhead
                    | exact Hzs | exact MI1 | exact Htop | exact Hlo7 | exact HAlo
                    | (clear - Hlo128; lia) | (clear - Eni Hoff Hinr Hdl; lia) | (clear - Hain; lia)
                    | (clear - Hsize; lia) | (clear - Hinr Hsize; lia) | (clear - Eni Hle; lia)]
          | intros ms' (m1 & b0 & b1 & b2 & b3 & b11 & -> & FRn & GHn & ZSn & MUn & WMn & MIn);
            exists m1, b0, b1, b2, b3, b11; split; [reflexivity|];
            exact (vp_spill 0 Σ Σc c s st m mm m1 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ Henv0 HW
                     Hlo128 Htop HTPl LOWc MUn WMn MIn
                     (vp_frameS_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRn)) ].
      - rewrite Eni in Hzs.
        eapply (evt_mono bsegs);
          [ eapply (vp_w6z RT AF A) with (seek := g_seek g1) (lo := lo) (ai := s_ain (g_strm g1));
              first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact LOWc | exact INA | exact FR1 | exact Hhead
                    | exact Hzs | exact MI1 | exact Htop | exact Hlo7 | exact HAlo | (clear - Hlo128; lia)]
          | intros ms' (m1 & b0 & -> & FRn & GHn & ZSn & MUn & WMn & MIn);
            exists m1, b0, a1, a2, a3, a4; split; [reflexivity|];
            exact (vp_spill 0 Σ Σc c s st m mm m1 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ Henv0 HW
                     Hlo128 Htop HTPl LOWc MUn WMn MIn
                     (vp_frame1_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRn)) ]. }
    intros c2 HA2x.
    destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (m1 & b0 & b1 & b2 & b3 & b11 & -> & HW1) & HA2). clear HA2x.
    subst A.
    exact (vp_from_e CP Σ Σc c s st m m1 lo g0 g1 fmt args slots out Fm VA PMc mo0 c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 rr t0 t1 t2 b0 b1 b2 b3 b11 a7 a6 t3 t4 t5 t6 F fc Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk
             Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW1 Hsz Hskp CRe LVM LV Hfc HA2).
  - (* the pending input reaches into the second half: gz_comp(state, Z_NO_FLUSH), then next_in = in *)
    destruct N9 as [[Eni Hoff]|(Eni & Eoff0 & Eain0)]; [| exfalso; clear - Hgt Eoff0 Eain0 Hsize; lia].
    assert (Hain0 : s_ain (g_strm g1) = 0).
    { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E|E]; [exact E|]. exfalso.
      pose proof (Hroom1 Hsz E) as R. rewrite Eio in R. clear - R Hgt. lia. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-.
      eapply (vp_w6c RT AF A) with (seek := g_seek g1) (lo := lo) (ni := ni) (ai := s_ain (g_strm g1));
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact LOWc | exact INA | exact FR1 | exact Hhead
              | exact Hzs | exact MI1 | exact Htop | exact Hlo7 | exact HAlo
              | (clear - Hlo128; lia) | (clear - Eni Hoff Hinr Hdl; lia) | (clear - Hain; lia)
              | (clear - Hsize; lia) | (clear - Hinr Hsize; lia) | (clear - Eni Hgt; lia)]. }
    intros c2 HA2x.
    destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (m1 & b2 & b3 & b4x & -> & FRSa & GHa & ZSa & MUa & WMa & MIa) & HA2).
    clear HA2x.
    pose proof (vp_spill 0 Σ Σc c s st m mm m1 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ Henv0 HW
                  Hlo128 Htop HTPl LOWc MUa WMa MIa (vp_frameS_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRSa)) as HW1.
    pose proof HW1 as ((Henv1' & _ & _ & _ & _ & _) & Hfr1' & Hgzf1' & ART1' & MI1' & STK1' & _ & _ & _ & _ & _ & _
                       & _ & _ & _ & _ & _ & _ & _ & Hec1').
    rewrite <- EA in Hgzf1'.
    pose proof (HCOMP2 g1 A Z_NO_FLUSH 0) as HCo. rewrite Hpcc in HCo.
    rewrite vp_mbind_assoc.
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    + apply HCo; [unfold Z_BLOCK, Z_NO_FLUSH; lia | exact Hmw1 | exact Hfresh1 | exact Hmsg1 | exact Hout1
                 | (clear - Hain0; lia) | exact Hsz].
    + exact (conj Henv1' (conj Htp (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))).
    + split; [split; [exact Hgzf1'| reflexivity]|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact Hwr1|].
      split; [| split; [| exact Hec1']].
      * intros bs off' ua Eu Ha. rewrite Eoff in Eu. discriminate.
      * intros bs off' Eu Ha. rewrite Eoff in Eu. discriminate.
    + cbv beta. rewrite Eoff. constructor.
    + rewrite Esp. clear - Hlo Hstk_c. lia.
    + rewrite Esp. exact E16.
    + exact Hfc.
    + exact (pin_fdfs_only PMc mo0 Hfdo).
    + exact (pin_mat_stable PMc mo0 Hms).
    + exact ART1'.
    + split; [rewrite Esp; exact STK1'|]. split; [exact LOWc|].
      split; [rewrite Esp; unfold RT_STACK; clear - Hlo Hstk_rt; lia|]. split; [rewrite Esp; clear - Htop; lia|].
      rewrite Esp. exact E16.
    + rewrite Esp, (rt_ceil_vsh RT Σ Σc VS1). clear - Hceil. lia.
    + rewrite FRS1. clear - Hfk Hfkc. lia.
    + clear - CR Hcr OLn Ecn. lia.
    + change (Z.of_nat 0) with 0. clear - LVM. lia.
    + exact HA2.
    + intros [g2 r2] st2 cf2 (Σ2 & HAs2 & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
      cbv beta in CR2. cbn [fst] in CR2.
      destruct (asta_eq RT Σ2 _ _ cf2 HAs2) as (ms3 & (Hpost & Haft) & HC3).
      destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                         -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
      destruct Haft as (ART2 & MI2 & STK2). rewrite Esp in STK2. cbn [ms_mem] in ART2, MI2, STK2.
      destruct HR2 as (((He0 & Hf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & _ & Hsz2 & Hxp2 & _ & Hdir2 & _ & Hs02
                       & Hec2).
      cbn [fst snd] in Hf2, Hfresh2, Hmsg2, Hout2, Hwb2, Hused2, Hsz2, Hxp2, Hdir2, Hs02, Henv2, Hlive2, Hbd2, LK2.
      replace (ret_pc (wz VP_RC)) with (wz VP_RC) in HC3 by (symmetry; apply ret_pc_even; unfold VP_RC; lia).
      cbv beta iota.
      replace (s_ain (g_strm g2) =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hs02).
      cbv iota. rewrite gret_mret. apply (implMA_mret_bind nstep obsF). cbv beta iota.
      destruct Hwb2 as (Emd2 & Efd2 & Hsr2 & Hsi2 & Hsw2).
      assert (Hmw2 : g_mode g2 = GZ_WRITE) by (rewrite Emd2; exact Hmw1).
      pose proof (Hsz2 Hsz) as Esz2.
      assert (Hsz2n : g_size g2 <> 0) by (rewrite Esz2; exact Hsz).
      destruct (Hsr2 Hsrc1 Hroom1) as [Hsrc2 Hroom2].
      assert (Hapi2 : api_ok (Some g2)).
      { apply api_of_wA; [exact Hmw2| exact Hfresh2| exact Hmsg2| exact Hout2| exact Hsrc2| exact Hroom2
                         | intros Hn; exfalso; exact (Hn Hs02)| exact (Hsi2 (ex_intro _ off Eoff))| exact (Hsw2 Hszw1)]. }
      (* gzvprintf's frame kept by gz_comp; the client framed from the entry *)
      assert (FRS2' : rw_cells bsegs m2 (bv_unsigned sp + -128)
                        (vp_frameS (wz ((A + 120) ≫ 3 + SHB)) (wz (A + 120)) (wz (A + 144))
                                   s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
      { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FRSa). intros y Hy. eapply Labove; [exact Hfr2| rewrite Esp; lia|].
        unfold ERRNO_IV. cbn [outside]. split; [|exact I]. clear - Hy HTPl Hlo128. unfold TP_A in *. lia. }
      assert (Hfr12 : frame c s st2 m m2 sp ERRNO_IV).
      { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1' (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Esp; lia)
                                               (fun y Hy => Hy))). }
      assert (HW2 : VPI 0 Σ Σ2 c s st2 m m2 lo sp tp g0 g2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
      { unfold VPI, VPG. rewrite <- EA.
        split; [exact (conj Henv2 (conj Htp (conj Hlive2 (conj Hcl2 (conj Hcf2 Hbd2)))))|].
        split; [exact Hfr12|]. split; [exact Hf2|]. split; [exact ART2|]. split; [exact MI2|]. split; [exact STK2|].
        split; [do 3 eexists; exact (vp_frameS_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRS2')|].
        split; [rewrite FRS2; exact FRS1|]. split; [rewrite SP2; exact SP1|]. split; [rewrite VS2; exact VS1|].
        split; [exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK2)|].
        split; [exact Hapi2|]. split; [rewrite Emd2; exact Emd1|]. split; [exact Hmw0|].
        split; [rewrite Efd2; exact Efd1|]. split; [rewrite Hused2; exact Hu1|]. split; [rewrite Hxp2; exact Hx1|].
        split; [rewrite Efd2; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 Hwr1)|].
        split; [| exact Hec2].
        apply (sz_keep_trans _ _ _ Hszk1).
        apply sz_keep_of; [exact Emd2| intros _; exact Esz2| intros E; exfalso; exact (Hsz E)| rewrite Hxp2; lia]. }
      (* gz_comp's handle at the state block; the walk: next_in = in *)
      pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] Hok2]. cbn in Hfile2.
      destruct (Hok2 g2 eq_refl) as [Hgok2 _].
      destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2
                         & pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfld2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
      unfold GZ_OFF_STRM in Hzs2. rewrite Hs02 in Hzs2.
      pose proof Hfld2 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
      destruct (G1 Hsz2n) as (qin2 & Epin2 & Einp2).
      assert (INA2 : In (A, 248) (rt_live RT Σ2)).
      { rewrite Forall_forall in Hlive2. pose proof (Hlive2 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
        rewrite <- Hfile2 in Xl. exact Xl. }
      assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOWc).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
                (asta_pin RT Σ2 _ _ cf2 HC3)).
      { intros ms <-.
        eapply (vp_w7 RT AF A) with (seek := g_seek g2) (lo := lo);
          first [exact HAp0 | exact HA8 | exact HAh | exact ART2 | exact LOW2 | exact INA2 | exact FRS2' | exact Hhead2
                | exact Hzs2 | exact MI2 | exact Htop | exact Hlo7 | exact HAlo | (clear - Hlo128; lia)]. }
      intros c4 HA4x.
      destruct (ASTA_unpack RT Σ2 _ _ c4 HA4x)
        as (ms4 & (m3 & b0 & b1 & b2' & -> & FR3 & GH3 & ZS3 & MU3 & WM3 & MI3) & HA4).
      clear HA4x.
      set (gv := set_src (SrcIn 0) g2) in *.
      assert (ART3 : ART RT Σ2 m3).
      { apply (ART_of_munch RT AF Σ2 m2 m3 _ lo ART2 LOW2 MU3 WM3).
        apply wclient_cons; [| apply wclient_nil]. intros y Hy. right; right; left. exists A, 248.
        split; [exact INA2| clear - Hy; lia]. }
      assert (Hsep_in2 : A + 248 <= inp2 \/ inp2 + zlen (b_data (g_in g2)) <= A).
      { pose proof Hdisj2 as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ g2 qin2 Hsz2n Epin2) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Hfile2, <- Einp2 in D1. unfold GZ_STATE_SIZE in D1. lia. }
      assert (Hrel3 : GzRel.gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 (addr (g_self g2)) gv).
      { eapply (gz_rel_zin bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
                 m2 m3 g2 gv nxt2 inp2 outp2 start2 skip2 ni2 inp2 no2 ti2 to2 how2 eof2 past2 rst2 ao2 pad02 pad12 p12 p22
                 nxt2 start2 skip2 no2 how2 eof2 past2 rst2 ao2).
        - exact Hsz2n.
        - exact Hfld2.
        - exact Hmem2.
        - rewrite <- Hfile2. exact Hz2.
        - exact Hdisj2.
        - exact Hrng2.
        - eapply zf_hzin_keeps; [exact Hsz2n| exact Epin2| exact Hdisj2| | exact WM3].
          eapply munch_weaken; [| exact MU3]. intros y Hy. cbn [outside] in Hy |- *.
          rewrite <- Hfile2 in Hy. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hy. destruct Hy as (Hy1 & _).
          clear - Hy1. split; [lia| exact I].
        - rewrite <- Hfile2. exact GH3.
        - rewrite <- Hfile2. unfold GZ_OFF_STRM. change (s_ain (g_strm gv)) with (s_ain (g_strm g2)). rewrite Hs02.
          exact ZS3.
        - refine (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj G6 (conj _ (conj G8
                    (gv_f9 gv inp2 eq_refl Hsz2n ltac:(unfold zlen; lia)))))))))).
          intros Hn. exfalso. apply Hn. exact Hs02.
        - pose proof Hmem2 as (Hinm2 & _). change (b_data (g_in gv)) with (b_data (g_in g2)).
          eapply u8arr_transport; [exact (Hinm2 Hsz2n)| exact MU3| exact WM3|].
          unfold gz_bytes. rewrite length_map. cbn [disjoint_from]. clear - Hsep_in2. unfold zlen in Hsep_in2.
          split; [lia| exact I].
        - intros Hn. exfalso. apply Hn. exact Hs02.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      assert (Hgzf3 : gzf st2 m3 A (Some gv)).
      { split; [split; [exact Hfile2| rewrite Hfile2; exact Hrel3]|].
        intros g' E. injection E as <-. split; [apply gv_ok_src; exact Hgok2| split; [exact Hnz| exact Hhi]]. }
      assert (Hin_b2 : In (A, A + 248) (fp_of addr (owned (Some g2)))).
      { change (owned (Some g2)) with ((g_self g2, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g2).
        cbn [fp_of map fst snd]. left. rewrite <- Hfile2. reflexivity. }
      assert (MUo3 : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g2))) m2 m3).
      { eapply munch_weaken; [| exact MU3]. intros y Hy. cbn [outside] in Hy. destruct Hy as [_ Ho].
        pose proof (outside_mem _ _ _ _ Hin_b2 Ho) as O1. cbn [outside]. clear - O1. split; [lia| exact I]. }
      assert (Hapi3 : api_ok (Some gv)).
      { apply api_of_wA; [exact Hmw2| exact Hfresh2| exact Hmsg2| exact Hout2| intros _; exists 0; reflexivity
                         | intros _ Hn; exfalso; exact (Hn Hs02)| intros _; reflexivity| exists 0; reflexivity
                         | exact (Hsw2 Hszw1)]. }
      assert (HW3 : VPI 0 Σ Σ2 c s st2 m m3 lo sp tp g0 gv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
      { subst A.
        apply (vp_step (api_ok (Some g2)) (api_ok (Some gv)) 0 0 Σ Σ2 c s st2 m m2 m3 lo sp tp g0 g2 gv ra s0 s1 s2 s3 s4
                 s5 s6 s7 s8 s9 s10 s11 _ _ _ Henv0 HW2 Hlo128 Hsp63 HTPl MUo3 WM3 MI3 ART3
                 (vp_frameS_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR3) eq_refl Hgzf3 Hapi3 eq_refl eq_refl).
        - change (gz_used g2 <= gz_used g0 + 0). rewrite Hused2. exact Hu1.
        - change (x_pos (g_x g0) <= x_pos (g_x g2)). rewrite Hxp2. exact Hx1.
        - apply (sz_keep_trans _ _ _ Hszk1).
          apply sz_keep_of; [exact Emd2| intros _; exact Esz2| intros E; exfalso; exact (Hsz E)|].
          change (x_pos (g_x g1) <= x_pos (g_x g2)). rewrite Hxp2. lia. }
      assert (Hskp3 : gz_skp gv = 0).
      { change (gz_skp g2 = 0). unfold gz_used in Hused2. unfold gz_skp in Hskp |- *. clear - Hused2 Hxp2 Hskp. lia. }
      assert (CR3 : rt_credit RT Σ - CP + (gz_PhiN C KC phi gv + (C + KC) * zlen out) <= rt_credit RT Σ2).
      { change (gz_PhiN C KC phi gv) with (cr_backN C KC phi g2). clear - CR CR2 Ecn. lia. }
      subst A.
      exact (vp_from_e CP Σ Σ2 c s st2 m m3 lo g0 gv fmt args slots out Fm VA (fun _ => True) (cfg_model cf2) c4 ra sp gp
               tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz VP_RC) v0 v1 v2 b0 b1 b2' e3 e4 e7
               e6 v3 v4 v5 v6 FF2 fc2 fdfs_only_true mat_stable_true Henv HART Hcall
               Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW3 Hsz2n Hskp3 CR3
               ltac:(clear - LVM LV2; lia) ltac:(clear - LV LV2; lia) Hfc2 HA4).
Qed.

(** zlib 1.4: gz_init's ASan statement does not say that it leaves size = want ([size_want], which the API
    invariant holds); the model's run gives it. *)
Lemma vp_implMA_path : forall {X : Type} (act : @M St X) (s0 : St) (Q : X -> St -> config -> Prop) (cf : config),
  implMA bsegs node nstep obsF act s0 Q cf ->
  implMA bsegs node nstep obsF act s0
    (fun a s' c' => (exists mo tr mo1, tpath nstep (act s0) mo tr (Exc.Ok (a, s')) mo1) /\ Q a s' c') cf.
Proof.
  intros X act s0 Q cf H Hu. eapply cps_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros c' (a & s' & mo1 & Hp & Ho & HQ). exists a, s', mo1. split; [exact Hp|]. split; [exact Ho|].
  split; [exists (cfg_model cf), [], mo1; exact Hp| exact HQ].
Qed.

Lemma vp_tpath_gbind_inv : forall {X Y : Type} (c : @M St X) (k : X -> @M St Y) (s0 : St) mo tr (r : Y * St) mo',
  tpath nstep (gbind gops c k s0) mo tr (Exc.Ok r) mo' ->
  exists tr1 (a : X) (s1 : St) mo1 tr2,
    tpath nstep (c s0) mo tr1 (Exc.Ok (a, s1)) mo1 /\ tpath nstep (k a s1) mo1 tr2 (Exc.Ok r) mo'.
Proof.
  intros X Y c k s0 mo tr r mo' H. rewrite gbind_mbind in H. unfold mbind in H.
  apply ITree.tpath_ebind in H. destruct H as [[_ E]|(tr1 & [a s1] & mo1 & tr2 & H1 & H2 & _)]; [discriminate E|].
  exists tr1, a, s1, mo1, tr2. split; [exact H1| exact H2].
Qed.

Lemma vp_tpath_gret_inv : forall {X : Type} (a : X) (s0 : St) mo tr (r : X * St) mo',
  tpath nstep (gret gops a s0) mo tr (Exc.Ok r) mo' -> r = (a, s0).
Proof.
  intros X a s0 mo tr r mo' H. rewrite gret_mret in H. unfold mret in H. cbn [tpath] in H.
  destruct H as (E & _ & _). injection E as E. symmetry. exact E.
Qed.

Lemma vp_init_want : forall (g : G) (s0 : St) mo tr (g' : G) (z : Z) (s' : St) mo1,
  tpath nstep (gz_init gops g s0) mo tr (Exc.Ok ((g', z), s')) mo1 -> z = 0 -> size_want g'.
Proof.
  intros g s0 mo tr g' z s' mo1 H Hz. unfold gz_init in H.
  destruct (g_direct g =? 0) eqn:Ed.
  all: repeat (cbn [set_in g_direct] in H; rewrite ?Ed in H; cbn [set_in g_direct] in H;
               apply vp_tpath_gbind_inv in H;
               let xx := fresh "xx" in destruct H as (? & xx & ? & ? & ? & _ & H);
               lazymatch type of xx with option _ => destruct xx | sum _ _ => destruct xx | _ => idtac end).
  all: cbn [set_in g_direct] in H; rewrite ?Ed in H; cbn [set_in g_direct] in H.
  all: try (apply vp_tpath_gret_inv in H; injection H as E1 E2 _; subst;
            first [ discriminate | lia | (unfold size_want; right; reflexivity) ]).
Qed.

(** gz_error keeps the fields' C ranges (GzBW/PGzflushB's [fl_gz_ok_err], whose proof this is). *)
Lemma vp_gz_ok_err : forall (g g' : G) err, gz_ok g -> err_result g err g' -> in_int err -> gz_ok g'.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzvprintfB ()) [] "#2iXp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000p,3ptrp,2DSp,2ISO3S10Q10g001cS11g002AS12!sN3f2O4S13g0128!sB43f1f2O6g013TS14Q11!s%$!s/,g00mXg00kd!sb%g001CS15Q11O1O2O1S16Q16g007gS17g003XS18Q10f!s|$nS19!tD40g015BS1:!s@41g016VS1;!u<5f7O5!s$$3Q17g017kS1<Q18Q11f1f!s=$!s2%g018ES1=O3S1>O2Q!sL+2g008^S1?O3S1@!s;-=SS1Ag00>fS1B!tH47O4O1O3O2O2O2i204msg'pB0120O2i214err!s6%1O2i225have!s7%2g00E0S1Cf3O1Q!wb65O4pB1000f0!w?2Q!vv$Q17!tv$0f8Q!vg7Q!vb7Q!v]89!v]-!v2,1f7O3Q!vF+!v4+Q1AQ!v&69!v&/!uz'!ur'!u5?9!u5a3f:!u5:8!u5/!s:$3Q!xP%D!s6,!uB8:!uB=Q1Cf7!wx99!wx5!u`1;!u`a5f<!u`::!u`45!u`&E!s6,!u`8<!u`7!u16<!u1L2!u176f=!u182f;!}T+2Q1=O3!u;/6!u;&F!s6,!u;8=!u;5Q1Cf;!wm9=!wm/!uY->!uYL4!uY78f?!uY84f=!uY+4!uY48!uY$!s3,!uV8?!uV/!u#,?!u#71!u#75!u#79f@!u#85f>!t`+5!u#49!u#/9!u#:@!u#,Q1Cf?!wO9A!wO/!uH$A!uH73!uH77!uH7;fB!uH'g010bS1GQ10!sz74!sz78!sz7<fC!sz%!sp$!vE-9fB!u~/!vE$S1H!sG,=!vH/=!vH:D!vH'S1I!vK%CO1Q13!v7%!s+%i232!#9M%!wp18fA!yR/!wp2<!tN/<!tN:C!wp/7Q1HQ1I!tT+!wy4!vi77!vi7;!vi7?fF!we&!xf-!t|';fD!t{+;!uB4@!uB/@!uB:G!uB'Q1CfFO1fF!z47IO4!u`$7g008BS1JQ1?!sw:JO4S1KO1S1LO2g009<S1MQ1Lg009XS1Ng00:5S1Og00:SS1Pg00;8S1QO1O1S1RQ!s@$@6S1SQ!s%,!sD$!sH%TO1S1UO2S1V!wG+7Q!t`$g00@[S1WQ!tN%XO2!s>$Xg00AnS1YQ1Rg00BKS1Z!u,9[O2S1\!s}0g00;]S1]g00<:S1^O1g00C^S1_!t4&`!t4&`Q1^!s`+Cg00FHS1a!t69bO1!sM+G[S1c!sM7!sJ&!uR&Q1[O2Q1MQ1[Q!up4OQ1P!s%'!vg&dO1S1eO1S1fg00HlS1g!tZ9h!u6&h!sm1!s%5SQ!wB%i!wR'!s$/S1j!us0J?S1k!uL>Cg00KTS1l!upEg00LfS1m!u59n!v4&nQ1NQ!yU$Q1iO1S1oO2S1p!tc0N:S1q!tcBOLS1r!sJBP_S1s!sJBR3S1t!sJBSJS1u!uwHT^S1v!uw9w!uw&wQ!ud-8Q11g00V1S1x!s]7g00WDS1y!sM%WdS1z!sh$?O2!z&$O!y^$n010!s#$20000!#;8%Cg00XAS1{!u/HYSS1|!sJ,g00ZeS1}!uA9~O3S!#B%$MQ20!x?-!z?%eO1S21O1S22O1S23O2S24!~b6\8S25!t&,Q!s~%6!{N%26Q!~@1!s^,]KS27!s^48!t^&8Q!t;%g00^^S29!w'%Q1bg00_7S2:O3O1!t0$!sj0!ua5KO4O3Q1Y!uS$Z!sE7S2;!#Bs$100!v,$7Q!t>,[Q1?!t9%!xS&42S2<!s1%5CS2=!sx%g006VS2>!tM8!uu$YQ!xn$Q1zQ!#4V5KO4Q2:O2S2!x}+Q1R!y$1Q!tv$!#<e%!#8k$`KS2@!xL7!u5&!tx$Q!ts-a_S2A!tsE2?!xz'!zV4!tT6c1S2B!#MR&7!|,$?f!yo%f0!#5>/22!#4r'2O2i241cpB0124S2Cg00cRS2D!tl%Q!#TS%g00coS2E!{e83S2F!|6&M!ub'FO2Q2!#<O$g00eBS2G!|I9O2!s$Q!#?RI<!#?R6@!#?R6DfK!#?R&f0!|$+!#=~9LO4O1S2H!|,&H!#:44?Q1W!s`7MO4S2IO1S2J!}J&J!{u=!sS$KO2S2L!t,2]Q1^O1Q1_Q!ss%M!ss&M!#<w/!{B7!sz$N!#7/&Q!#<m5M!#<m32K!u_&K!u_5fQ!#<K5!t3$O!tb&OQ!#;f-Q!#;a5!t@,CQ!#;\5!t_5!#;W5!tA$P!tv&P!#8^-CQ!#;?5!tA0r!sEAs!sEAt!sEAu!uFGv!uF9Q!uF&Q!#:~2Q!#:y5MO4!#5++2Q!#:oHQ!#:j5!tn6!#:e,!#7}6!t{$RO3S2S!u$&SQ!#:=4Q!#:8/!sV%T!y;&TQ!{J1!sY+7!sY4U!t1&U!t1'!#8n'2NQ!#:%LNO4S2VO3S2W!}8=!sK$XO2S2Y!#:292K!#:2/!#831Q!#9{5N!#9{H!tI$Z!#9~%[!#9~=X!#8P/Q!#9y5M!#9y9Q!#9t5!tl42[!#9t=!tJ3B!sX$CQ!#9/2Q!#9&5M!#9&$\!#9&2\!#9&+Q!#8}5M!#8}X!#7@C!w6$]O1S2^!zR&^Q2YO!#6v;!sQ$_!sQ&_!#6v02Z!#6_>N!#6_4X!{:&X!#6_I!t{$!#N<%2`!#6_CN!#6_@N!#6_F!tA$a!tv&a!#6_CN!#6_@N!#6_@N!#6_@N!#6_@N!#6_F!uF$b!uF&b!#6_FN!#6_/b!#6_\N!#6_@!#4D$c!ti&c!#6HD!sV$d!x|&d!zt2!sY+W!sw&W!#664Z!#66MO!#I9@OO4S2eO!#I9:2X!#6,RO!#6,HO!#I&'f!#6&=e!#6&CN!#6&M!ti42f!#6&=e!#6&]N!#6&$g!#6&2g!#6&@N!#6&T!#H#I@!#H#6D!#H#6HfO!#H#7!#7'7PO4O1S2!#Z6%2h!y~=P!wB%O!#7D8!t%6Q!t%%i!t%&i!#GPCQO4S2j!#7o>Q!}~5Z!sm9k!}2&k!#8-I!s[$l!ty&l!#8-CQ!#8-@Q!#8-F!tA$m!tv&m!#8-CQ!#8-@Q!#8-@Q!#8-@Q!#8-@Q!#8-F!uF$!#^`%2n!#8-FQ!#8-/n!#8-\Q!#8-@!#6S5!t{$oO3S2p!u$&p!#8ED!sV$q!y;&q!|9&2k!{}1!sa+7!sa4r!t9&r!#8_4j!#8_MRO4S2sO3S2t!}e=!sK$uO2S2v!#8h:k!#8hRR!#8hH!tI$w!#8k%x!#8k=u!#8kCQ!#8kM!tl42x!#8k=u!#8k]Q!#8k$y!#8k2y!#8k@Q!#8kV!#6jHR!#6j$z!zZ&z!#GD1w!#6S>R!|K42u!zg&u!#6<I!x`${!tK&{!#6<CR!#6<@R!#6<F!tA$|!tv&|!#6<CR!#6<@R!#6<@R!#6<@R!#6<@R!#6<F!uF$}!uF&}!#6<FR!#6</}!#6<\R!#6<@!#3q$~!ti&~!#5}DsO3S30!x|%30Q2vO!#5u6t!sw&t!#5c4w!#5cMS!#GD@SO4S3!}'$!#5Z8u!#5ZRS!#5ZHS!#GD&32!#5W<!tg$!#5W@R!#5WM!ti432!#5W<!tJ4!#5WNRO4O3S33!#5W133!#5W@R!#5WR!#GBID!#GB6H!#GB6LfS!#GB4!#6X?TO4O1S34!{5&4!#FDCUO4S35!#6o>U!|~5Z!sm96!|2%36!#7-I!s[$7!ty&7!#7-CU!#7-@U!#7-F!tA$!#te%38!#7-CU!#7-@U!#7-@U!#7-@U!#7-@U!#7-F!uF$9!uF&9!#7-FU!#7--39!#7-\U!#7-@!#5S5!t{$:O3S3;!u$&;!#7EC!sV%<!y;&<!#69%36!}$'!#7M17!sa4=!t9&=!#7_335!#7_MVO4S3>O3S3?!#7e<!sK$@O2S3A!#7h936!#7hRV!#7hH!tI$B!#7k%C!#7k=@!#7kCU!#7kM!tl43C!#7k=@!#7k]U!#7k$D!#7k2D!#7k@U!#7kT!{W$3B!#5j>V!{b43@!y~&@!#5SI!ww$E!{>&E!#5SCV!#5S@V!#5SF!tA$F!tv&F!#5SCV!#5S@V!#5S@V!#5S@V!#5S@V!#5SF!uF$G!uF&G!#5SFV!#5S/G!#5S\V!#5S@!#30$!#~>%3H!#5<D!sV$I!x|&IQ3AO!#5453?!sw&?!#4z4B!#4zMW!#E[@WO4S3JO!#E[:3@!#4qRW!#4qHW!#E['K!#4n=J!#4nCV!#4nM!ti43K!#4n=J!#4n]V!#4n$L!#4n2L!#4n@V!#4nP!#EYIH!#EY6L!#EY6PfW!#EY-!#Dr7X!~&/!#6'4Y!|:5Z!sK7S3M!{F&M!#6BI!s[$N!|D&N!#6BCY!#6B@Y!#6BF!tA$O!tv&O!#6BCY!#6B@Y!#6B@Y!#6B@Y!#6B@Y!#6BF!uF$!$/>%3P!#6BFY!#6B/P!#6B\Y!#6B@!#4g5!t{$QO3S3R!u$&R!#6YD!sV$S!y;&S!#Do&M!|>'!#Do>!sa$T!t9&T!#6s3!{q6Y!#4r$!#7/IZO4S3UO3S3V!#75<!sK$WO2S3X!#78:M!#78RZ!#78H!tI$Y!#7;%Z!#7;=W!#7;CY!#7;M!tl43Z!#7;=W!#7;]Y!#7;$[!#7;2[!#7;@Y!#7;R!#5q:Z!{i43!#|u%3W!#5ZI!wj$\!{E&\!#5ZCZ!#5Z@Z!#5ZF!tA$]!tv&]!#5ZCZ!#5Z@Z!#5Z@Z!#5Z@Z!#5Z@Z!#5ZF!uF$^!uF&^!#5ZFZ!#5Z/^!#5Z\Z!#5Z@!~{%_!ti&_!#5CD!sV$!$1o%3`Q3XO!#5;53V!sw&V!#Dv4Y!#4mM[!#Dv@[O4S3aO!#Dv;W!#4dR[!#4dH[!#Dv'b!#4a=a!#4aCZ!#4aM!ti43b!#4a=a!#4a]Z!#4a$c!#4a2c!#4a@Z!#4aN!#DtIL!#Dt6P!#Dt6Tf[!#Dt1!#5b4\!{q5!yj5]O4S3d!z}&d!#5yI!s[$e!{{&e!#5yC]!#5y@]!#5yF!tA$f!tv&f!#5yC]!#5y@]!#5y@]!#5y@]!#5y@]!#5yF!uF$g!uF&g!#5yF]!#5y/g!#5y\]!#5y@!#4F5!t{$hO3S3i!u$&i!#68D!sV$j!y;&j!#DU&d!{w'!#DU>!sa$!$19%3k!#DUF]!#DUO^O4S3lO3S3m!#6l<!sK$nO2S3o!#6o:d!#6oR^!#6oH!tI$p!#6r%q!#6r=n!#6rC]!#6rM!tl43q!#6r=n!#6r]]!#6r$r!#6r2r!#6r@]!#6rP!#=8-!$3_%3n!#59I!wI$s!z|&s!#59C^!#59@^!#59F!tA$!#{]%3t!#59C^!#59@^!#59@^!#59@^!#59@^!#59F!uF$!$+y%3u!#59F^!#59/u!#59\^!#59@!~Z%v!ti&v!#4zD!sV$w!x|&wQ3oO!#4r53!$<{%3m!#D44p!#4LM_!#D4@_O4S3xO!#D4;n!#4CR_!#4CH_!#D4'y!#4@=x!#4@C^!#4@M!ti43y!#4@=x!#4@]^!#4@$z!#4@2z!#4@@^!#4@L!#D2IP!#D26T!#D26Xf_!$Hw7!yI5`O4S3{!z\&{!#5XIaO4S3|!{Z&|!#5XCa!#5X@a!#5XF!tA$!$4s%3}!#5XCa!#5X@a!#5X@a!#5X@a!#5X@a!#5XF!uF$!$5P%3~!#5XFa!#5X/~!#5X\aO!#CkRaO4S40O3S41!u$%41!#5oC!sV%!sI$JQ42!#4c<!t'$!%:>-!#D&:!sx%4!tP&4!#D&Fa!#D&ObO4S45O3S46!t}=!sK$7O2S48!#6e943!#6eRb!#6eH!tI$9!#6h$4:!#6h<47!#6hCa!#6hM!tl44:!#6h<!tJ4!#6hNaO4O3S4;!#6h14;!#6h@a!#6hN!#50@!w%$!$/$%4<!#50Cb!#50@b!#50F!tA$!$/`%4=!#50Cb!#50@b!#50@b!#50@b!#50@b!#50F!uF$>!uF&>!#50Fb!#50-4>!#50\b!#50@!~:%!#}o%4?!#4qD!sV$@!x|&@Q48O!#4R54!$<9%46!#4@3!}c%!#4+Ic!#Cb@cO4S4AO!#Cb:47!#3{Rc!#3{Hc!#Cb&4B!#3x=A!#3xCb!#3xM!ti44B!#3x=A!#3x]b!#3x$C!#3x2C!#3x@b!#3xJ!#C`IT!#C`6X!#C`6\fc!#C`4!#4y7dO4S4D!z{&D!#4yCe!#4y@e!#4yFeO4S4E!{u&E!#4yCe!#4y@e!#4y@e!#4y@e!#4y@e!#4yF!uF$!$7'%4F!#4yFe!#4y/F!#4y\eO!#C'R!t{$GO3S4!$4z%4!$4zD!sV%!$4z%4I!#4+<!t'$J!{:'!#C'>!sx$!%3'%4K!#C'Fe!#C'OfO4S4LO3S4M!t}=!sK$NO2S4O!#6-:J!#6-Rf!#6-H!tI$P!#61%Q!#61=N!#61Ce!#61M!tl44Q!#61=N!#61]e!#61$R!#612R!#61@e!#61L!#4Q:f!#4Q@f!#4QF!we$!%4H%4S!#4QCf!#4Q@f!#4Q@f!#4Q@f!#4Q@f!#4QF!uF$!$/]%4T!#4QFf!#4Q/T!#4Q\f!#4Q@!}[%!%7H%4U!#4:D!sV$V!#4:%VQ4OO!#3s54!$9n%4M!#BL4P!#3MMg!#BL@gO4S4WO!#BL;N!#3DRg!#3DHg!#BL'X!#3A=!$1yDf!#3AM!ti44X!#3A=!$1y^f!#3A$Y!#3A2Y!#3A@f!#3AH!#BJIX!#BJ6\!#BJ6`fg!#|81!#4B4h!#4B@i!#4BFiO4S4Z!{>&Z!#4BCi!#4B@i!#4B@i!#4B@i!#4B@i!#4BF!uF$!%`5%4[!#4BFi!#4B/[!#4B\iO!#AmR!t{$\O3S4!$5|%4]!#4YD!sV$!%>Z%4^!#3M<!t'$_O2O!#AmC!sx$`!tP&`!#AmFi!#AmOjO4S4aO3S4b!t}=!sK$cO2S4d!#5O:_!#5ORj!#5OH!tI$e!#5R%!%7]=4c!#5RCi!#5RM!tl44!%7]=!tJ4!#5RNi!#5R$!%7]24!%7]Ai!#5RJ!#40:j!#40F!wD$h!z<&h!#40Cj!#40@j!#40@j!#40@j!#40@j!#40F!uF$!$,g%4i!#40Fj!#40/i!#40\j!#40@!}:%j!ti&j!#3qD!sV$k!#3q%kQ4dO!#AL6!%F;%4b!#AL4e!#3+Mk!#AL@kO4S4lO!#AL;c!~{Sk!~{Ik!#AL'm!~x>l!~xDj!~xN!ti44m!~x>l!~x^j!~x%n!~x3n!~xAj!~xG!#AJI\!#AJ6`!#AJ6dfk!#AJ1!#3y4l!#3yFmO4S4o!zu&o!#3yCm!#3y@m!#3y@m!#3y@m!#3y@m!#3yF!uF$!%=H%4p!#3yFm!#3y/p!#3y\m!#A'S!t{$qO3S4!%>7%4r!#48D!sV$!$4f%4s!#3+<!t'$tO2O!#A'C!sx$!$1}%4u!#A'Fm!#A'OnO4S4vO3S4w!t}=!sK$xO2S4y!#5-:t!#5-Rn!#5-H!tI$z!#51%{!#51=!$/aDm!#51M!tl44{!#51=!$/a^m!#51$|!#512|!#51@m!#51H!#3g@!v{$!$+`%4!$+`Dn!#3g@n!#3g@n!#3g@n!#3g@n!#3gF!uF$!$+`%4!$+`Gn!#3g/!$+`]n!#@bAvO3S5!|D$MQ50!#3PD!sV$1!#3P$51Q4yO!#@b6!&'X%4w!#@b4z!~cNo!#@b@oO4S5!yg$!~Z9x!~ZSo!~ZIo!#@b&53!~W=!tg$!~WAn!~WN!ti453!~W=!tJ4!~WOn!~W$54!~W254!~WAn!~WE!#@`I`!#@`6d!#@`6hfo!$;27!#3X4pO4S55!{M&5!#3XCq!#3X@q!#3X@q!#3X@q!#3X@q!#3XFqO4S5!$$L%56!#3XFq!#3X-56!#3X\q!#@AS!t{$7O3S5!%=i%58!#3oC!sV%9!#3o%9!~c=!t'$:!yw'!#@A=!sx%!%:q%5;!#@AFq!#@AOrO4S5<O3S5=!t}=!sK$>O2S5?!#4e95:!#4eRr!#4eH!tI$@!#4h%A!#4h=>!#4hCq!#4hM!tl45A!#4h=>!#4h]q!#4h$B!#4h2B!#4h@q!#4hF!#30:r!#30@r!#30@r!#30@r!#30@r!#30F!xd$C!{\&C!#30Fr!#30/C!#30\r!#30@!|:%D!ti&D!~qE!sV$!%<z%5EQ5?O!~R65!$<>%5!%Dx4!{c%!~+Js!#?b@sO4S5FO!#?b:5>!}{Ss!}{Is!#?b'G!}x>F!}xDr!}xN!ti45G!}x>F!}x^r!}x%H!}x3H!}xAr!}xC!#?`Id!#?`6h!#?`6lfs!#YB1!~y5t!~yAu!~yAu!~yAu!~yAu!~yGuO4S5I!|=&I!~yGu!~y0I!~y]u!#?'S!t{$JO3S5!$3h%5K!#38D!sV$L!#38%L!~+=!t'$!%3rF!sx%N!tP&N!#?'Fu!#?'OvO4S5OO3S5P!t}=!sK$QO2S5R!#4-:!%3rSv!#4-H!tI$S!#41%T!#41=Q!#41Cu!#41M!tl45T!#41=Q!#41]u!#41$U!#412U!#41@u!#41D!~g;v!~gAv!~gAv!~gAv!~gG!xC$!%-+%5V!~gGv!~g0V!~g]v!#>bA!{q$!%6k%5W!~PE!sV$!&c}%5XQ5RO!#>b6!%B$%5P!#>b4S!}cNw!#>b@wO4S5YO!#>b;Q!}ZSw!}ZIw!#>b'!%>K=!tg$!}WAv!}WN!ti45!%>K=!tJ4!}WOv!}W%!%>K25!%>KAv!}WA!#>`Ih!#>`6l!#>`6pfw!#>`1!~X5x!~XAy!~XAy!~XAy!~XGyO4S5\!{t&\!~XGy!~X0\!~X]y!#>AS!t{$]O3S5!%>D%5^!~oE!sV$!&Ho%5_!}c=!t'$`O2O!#>AC!sx$!&G%%5a!#>AFy!#>AOzO4S5bO3S5c!t}=!sK$dO2S5e!#3e:`!#3eRz!#3eH!tI$f!#3h%g!#3h=d!#3hCy!#3hM!tl45g!#3h=d!#3h]y!#3h$h!#3h2h!#3h@y!#3hB!~F;z!~FAz!~FAz!~FG!wz$!$/|%5!$/|Gz!~F0!$/|]z!#=xA!{P$!$/|%5!$/|D!sV%!$/|%5kQ5eO!#=x6!&MN%5c!#=x4f!}BN{!#=x@{O4S5!$/|<5!%7qS{!}9I{!#=x'!$/|=5!$/|Dz!}6N!ti45!$/|=5!$/|^z!}6%!$/|25!$/|Az!}6?!#=vIl!#=v6p!#=v6tf{!#=v1!~75|!~7A}!~7A}!~7G}O4S5!$0Z%5o!~7G}!~70o!~7]}!#=WS!t{$pO3S5q!u$&q!~NE!sV$r!~N&r!}B=!t'$sO2O!#=WC!sx$!%;Y%5t!#=WF}!#=WO~O4S5uO3S5v!t}=!sK$wO2S5x!#3D:s!#3DR~!#3DH!tI$y!#3G%z!#3G=w!#3GC}!#3GM!tl45z!#3G=w!#3G]}!#3G${!#3G2{!#3G@}!#3G@!}};~!}}A~!}}G!wY$!&Dg%5|!}}G~!}}0|!}}]~!#=6A!{/$!$0[%5}!}fE!sV$~!}f&~Q5xO!#=66!%A]%5v!#=64y!|yMp+01@!#=9?!sH&S60O!#=<;w!|vR!tD'!|yE!sP&!|y%61!|y=!tm$!|yA~!|yM!to861!||=!tM4!||O~!||$62!||262!||A~!||=!#=CIp!#=C6t!#=C6x!v0%!#=F0t!vU7A!~'@p+01B!~-F!sN&S6!uu$MQ63!~1F!s[&!yf,63!~4\!tw:!#=6@!u++!x>$!$/T%65!~QD!sV%!'8l%66!}B@!t-$7O2O!#=<B!s{%!$+_%68!#=<E!v^'!#3DOCO4S69O3S6:!u-@!sN$;O2S6<!#3M967!#3MUC!#3MK!tO$=!#3P%>!#3P=;!#3PB!y~+!#3SL!tu46>!#3S=;!#3S\!zv'3S6?!#3V2?!#3V?!{X+O!#3Y9!~1>C!~1J!wJ$!&>@%6@!~1JC!~10@!~1`C!~1A!{/%A!to&A!}oE!sV$B!}o&BQ6<!}M76:!sw&:!};4!zO%!||MD!#=BCDO4S6CO!#=B:6;!|sVD!|sLD!#=B'D!|p>C!|pGC!|pQ!tr46D!|p>C!|paC!|p%E!|p3E!|pDC!|p;!#=IIt!#=I6x!#=I6|!v4%!#=I0!}t8E!}tJFO4S6!%79%6F!}tJF!}t0F!}t`F!#=#V!u+$GO3S6!%7B%6!%7BD!sV%!%7B%6I!}#@!t-$!%7EF!s{%!$&[%6K!#=#IF!#=#RGO4S6LO3S6M!u-@!sN$NO2S6!%7N:6J!#32UG!#32K!tO$!%7T%6!%7T=6N!#35FF!#35P!tu46!%7Z=6N!#35`F!#35$!%7]26R!#35CF!#35<!}eD!v~$!%6m%6S!}eJG!}e0S!}e`G!#<[A!zc$!%6>%6T!}KE!sV$U!}K&UQ6!%4S76!%4S%6!%4S46P!|XQH!#<[CHO4S6VO!#<[;N!|OVH!|OLH!#<['W!|L>V!|LGG!|LQ!tr46W!|L>V!|LaG!|L%X!|L3X!|LDG!|L9!#<YIx!#<Y6|!#<Y5p+01A!v5%!$X[6!}S8IO4S6Y!zi&Y!}SJJ!}S/!s~9!sI$!}j^J!#<QVJO4S6ZO3S6!%4$%6[!~+E!sV$!&Bo%6\!|u@!t-$]O!#<QE!s{$!$$k%6^!#<QIJ!#<QRKO4S6_O3S6`!u-@!sN$aO2S6b!#3$:]!#3$UK!#3$K!tO$c!#3'%d!#3'=a!#3'FJ!#3'P!tu46d!#3'=a!#3'`!'d$$6e!#3'2e!#3'C!'c~9!}BCK!}BEK!}BbK!#<-A!z@$!&<'%6f!}$E!sV$g!}$&gQ6b!|^76!%;O%6!%;O4!y`%!|5ML!#<-CLO4S6hO!#<-;a!|+VL!|+LL!#<-'i!|%>h!|%GK!|%Q!tr46i!|%>h!|%aK!|%%j!|%3j!|%DK!|%7!#<+I|!#<+5p+01A!#</9E!v6%!#</,!}3>M!}3EM!}3bN!#;OVNO4S6kO3S6l!|T&l!}ME!sV$m!}M&m!|>@!t-$nO!#;OE!s{$!$$e%6o!#;OIN!#;OROO4S6pO3S6q!u-@!sN$rO2S6s!~I;n!~IVO!~IL!tO$t!~L&u!~L>r!~LGN!~LQ!tu46u!~L>r!~La!'WI$6v!~L3v!~LD!'WL7!|2@O!#:?A!y0$!%#q%6w!{pE!sV$x!{p&xQ6s!{N76!$-y%6q!#:?4t!z}QP!#:?CPO4S6yO!#:?;r!ztVP!ztLP!#:?'!$,;=!tm$!zqDO!zqQ!tr46!$,A=!tP4!zqRO!zq%!$,D26{!zqDO!zq5!#:=Hp!#:$$!#:@7E!#:@9I!v7%!#e#0!{~8Q!#92VRO4S6|O3S6!$+Z%6!$+ZD!sV%!$+Z%6~!{1@RO4S70O!#92E|O3S7!&8|%71!#92IR!#92RSO4S72O3S7!}9A!sN$4O2S75!}<:70!}<VS!}<L!tO$6!}?%77!}?=74!}?GR!}?Q!tu477!}?=!tP4!}?R!'I7$78!}?278!}?D!'I:5!{f=!xd%!'B+%79!{LD!sV%:!{L%7:Q75!{&77!$+Y%73!zp4!x+%!zYMT!#8fCTO4S7!+;$<74!zPVT!zPLT!#8f&7<!zM>!$$VGS!zMQ!tr47<!zM>!$$VaS!zM%=!zM3=!zMDS!zM3!#8dLE!#8d9I!#8d9M!v5%!#a/6!#8BD!'BK$7!&<`%7>!{qD!sm9VO4S7?O3S7!&;7%7@!z|@!sV$AO!#8YD!s{%B!tm&B!#8YIV!#8YRWO4S7CO3S7D!u-@!sN$EO2S7F!}/;A!}/VW!}/L!tO$G!}2&H!}2>E!}2GV!}2Q!tu47H!}2>E!}2a!'<5$7I!}23I!}2D!'<83!{4=!xb%!+Ax%7JQ7F!zP77!%3h%7D!#8#4G!z#QX!#8#CXO4S7KO!#8#;E!yvVX!yvLX!#8#'L!ys>K!ysGW!ysQ!tr47L!ys>K!ysaW!ys%M!ys3M!ysDW!ys1!#7}LI!#7}9M!#7}9Q!v3%!#7}5!#76E!'5E$7!'Ah%7N!z0@Y!w@%!#70A!t79!'$s$7!'A^%7O!#7GIZ!#7GR[!t6%P!u?@[O4S7Q!|I<!s[9ZO!#AaV[!|`L!tc$R!|c&S!|c>Q!|cGZ!|cQ!tu47S!|c>Q!|ca!xz&T!|c3T!|cD!'-r1!#6~3!%'3%7!%'34!vx%!y^M\!#6~C\O4S7U!y[<7Q!yDV\!yDL\!#6~'V!yA>U!yAG[!yAQ!tr47V!yA>U!yAa!~,&W!yA3W!yAD[!yA/!#6|LM!#6|9Q!#6|9U!v1%!#6|0!#5nM!'#o$7!+H]%7X!#5nI]!#5nR^!{6D^O4S7!%3I<7Y!{6V_!{6L!&x''7!%3O=!u/9_O4S7[!{PG^!{PQ!u447!%3o=!tP4!{PR!&xN$7!+QS27\!{PD!&xQ/!wz1[!wzV`!wzL`!wz+]!wzS`O4S7^!wzG_!wzQ!u447]!wz>^!wza_!wz%_!wz3_!wzD_!wz,!#4JLQ!#4J9U!#4J9Y!v/%!#4J+!#@pAa!#@pWb!yFLb!yF&!yCS!t0%!y@Db!y@Qc!u-L!&hk&!y_=!u-9c!u-4!yvR!&g^$7`!yv3`!yvD!&ga,!vO=c!vOQd!vOLd!vOZd!vOcc!vO%a!vO3a!vODc!vO'!}EMU!}E:Y!}E:]!uY%!}E-!w\8e!w\Qf!w\Lf!w\Zf!w\c!&T?$7b!w\3b!w\D!&TB'!tEWg!tE%!'Rv27c!tEDg!tE%!xyMY!xy:]!xy:ap+01h!xy/!uRRiO4O!+9t2!saJj!sa$!uyC!&>6%!t/Wk!t/Hk!#yp$!w$K]!w$:a!w$:ep+01l!#Hf-!u<Rm!u<H!&-r%!,=[%p+01d!sc%3!s8-Q1!#m/&!#J7%!x0%2Q!#kY$i!+}cKp+020O4S7dO1S7!'Wf%7e!#IM>!sV%fO2S7g!t32!+>5+!sv%!+^B%7h!+=y-!sQ+VO1S7i!#3a8!t3%!%B7%7j!uF47i!'Z}5!s^+!'S-%7!+]A5?Q7!$C|%7f!'>4H!s|+!+]b%7!+]b/!t\+k!s^<!'G&%7m!u<8l!s^<!'N^%7n!x<8m!s^<!$:X%7!%<?/!t>+q!s^<!&D3%7p!tv8r!s^<!$3Z%7q!s^8s!s^<!&CI%7r!s^8t!s^<s!s^&s!s^8u!s^<!%;{%7t!vn8v!s^<!&Co%7u!$VhH20O!$B?,7!'NqH!u5&p+01!};$!}}$e!tw8!#vXC!u+%vO3S7!$96%7!$96D!sV%!$96%7xQ!~:1!sY+7!sY4y!t1&y!#^_4!+_h$S7z!#VRJ21!#VRB21O4S7{O!#VR;f!#K6%S7|!#K9M!tG$!uf$!#A&B21!#QY'}!#^e={!#@n017Q7|Q1<Q7z!tw'm!tw%!tC$!#BzK!tv57}!#QC={!#BD_20!#@}$~!#@}2~!#:c'!}+'!#:i7!zF$8!wh$MQ80!{3&!s$Up+01X!#;C+e!#;l$3!#;j/j!vl$S81!s90A!#;891O4O1O3S8!{w0p+01k!}3+k!#<2O2O4S83O1S8!+R5%84!{,@!sV$5O2S86!t32!#<2+!sv%!+Q2%87!#<23!#<&;!t'$!%4'%88!#<&L!s^$!$3a%89!uv78!%6V%85!#<&L!s|$!$4/%8:!#<&L!s^$!&:P%8;!#<&L!s^$<!s^&<!#<&L!s^$!&0N%8=!#<&L!s^$!$-D%8>!#<&L!s^$?!s^&?!#<&L!s^$!%1~%8@!#<&L!s^$!%0m%8A!#<&L!s^$!$/,%8B!#<&L!s^$!&6z%8C!#<&I2!#<&-8C!#<&R!'sD$!s0$!#<&Y!u+$DO3S8!'=f%8E!#<&C!sV%FO!{I%FQ!~21!sY+7!sY4!+J6%8G!#<&388!#<&$8H!#<&K3O4S8IO3S8J!#4%?!sN$KO2S8L!#<3985!#<3&8M!#<3N3!#<3K!tR$N!#<6$8O!#<6<8K!#<638MQ1<Q8H!tz';!#<6W!ty48O!#<6<8!$'y`22O4O3S8P!#<618P!#<6I!zR$!,G-%8Q!#<6[S8Rp!#VX$!#;i&!+zM$S8SQ1G!s9%2!,S:'!zu&p+01m!|d+m!#;[O4O4S8TO1S8!%#_%8U!zX@!sV$VO2S8W!t~%X!t6-!#;^,!sy$Y!sy&Y!#;^%S8Z!sT,!#;a;!t1$!$vg%8!,dx&S8\!sa1c!sa<!'&J%8]!sa+^!v&08!&,_%8V!sG+_!sG-!#;j:!t&$!+5i%8!,@Z&S8a!te1k!sa<!&vE%8b!tD+c!sa1l!sa<!+-g%8!+-g&S8e!xL1m!sa<!#SO%8!+,R&S8g!tD1q!sa<!&}J%8h!tD+i!sa1r!sa<!#Uk%8!#Uk&S8k!sa1s!sa<!$h#%8l!sa+m!sa1t!sa<!#T;%8!#T;&S8o!sa1u!sa<!#S^%8!#S^&S8q!w$1v!sa<!#S%%8r!w$+s!s^$!#<0=4!#<0/r!#<0BS8t!u>/f0O2S8u!,^g%!}B$vO!#<3S!u2$wO3S8x!u7&x!#<3D!sV$y!{j&yQ!~b%!sV'!sY+7!sY4z!t1&z!#<34[!#<3%{!#<3K5!#Q7C5O4S8|O!#Q7:8V!#<&'}!#<&N5!#<&K5!#Q7&8~!#<#=|!#<#4}Q1<Q8{!tw'b!#<#W!tv48~!#<#=|!#<#`4O4O3S90!#<#190!#<#I4O4S9!$_s%91!#<#7S9!#;r7!s$3i252!-9;%5S93!#;v$!{t$!#;t/!|M$94Q8vO2S95!w=$X!s+$Z!s+$\!s+$^!s+$_!s+$a!s+$c!s+$e!s+$g!s+$i!s+$k!s+$m!s+$o!s+$q!s+$!~d$!}p1p+02!w_$M!s0$!#=?&!uUK62h!uU%6S96g011]S9!~S/?O2S98Q1M!s4$VO2S99O2S9:Q!~z0!#>I:3O4S9;O1S9<O2S9=Q1JQ9<Q8LO2S9>O2S9?!so-!#>&+!sZ%@O2S9A!sZ$@Q1^O2S9BO2S9C!uw/Q8NO2S9D!~k$N!tr&EO2S9F!sM0!#=t8!to$GO2S9H!yD$G!sg&IO2S9J!u[08KO2S9K!t6$!,g4$S9!u>$M!sM-!#>$:!t6$!tw$O!uF$!+aH$S9PO2S9Q!tw1k!sg<RO2S9S!tw$R!tP&TO2S9U!sg1l!sg<!sY$W!sg$!#@8$S9XO2S9Y!x=1m!sg<ZO2S9[!sg$!'I0$S9\O2S9]!tP1q!sg<!x4$_!sg$^!tP&`O2S9!#A&1r!sg<bO2S9c!sg$!#A,$S9dO2S9e!sg1s!sg<fO2S9g!sg$!#ly$S9hO2S9!#?p1t!sg<!x#$k!sg$!#?s$S9lO2S9!#?;1u!sg<nO2S9o!sg$!#?>$S9!vh$!#>^F!sg$rO2S9s!sg$!#>a$S9tO2S9u!sd$!#>d=3!#>d-9!#>dD9v!uJ/p+021O2S9w!#3u%!#6Z$S9xO2S9y!u41!#>m-8IO3S9zO2S9{!u+$!#=K$S9|O2S9}!s_0!#>\0!s_$~O2S:0!|F$~!#3B$:1O2S:!#>e38JO2S:3!}Y$J!t1%:!s'$5!#=@,!,jH$S:6O1S:!s`$8zQ8W!#=o&S:8O2S:9Q!#=u/!,ia&S::!#=uN4!#=u5!#@,$2S:;!#=^=V!#<0+S:<!u[&::Q1<Q:6!tP&9R!#=a'S:=!#=dN!te4:;!#=d=!tZ0>Q!#=gU3O4O3S:?O3S:@!uC$!#=j&:!%j?&S:A!y~+!#=m93O4S:BO2S:CQ1MQ:!#]'$S:DO2S:EO2S:FO2S:GO2S:HO2S:IO2S:!y%$KO2S:!yO$MO2S:NO2S:OO2S:PO2S:QO2S:RO2S:SO2S:TO2S:UO2S:!t,$WO2S:XO2S:YO2S:ZO2S:[O2S:\O2S:]Q97Q98Q99g019]g01:DS:^p,5fk_ofg01:^S:_O1!s8-<7S:`!$%K$Jg01=PS:a!sE'Q:_O1O1S:bQ!s;/`!s;%cO2S:dg01>0g01>U!va$^Q:a!sp%?4!sm0Q:bg01?VS:e!sO$bO2!sx0Q:cQ!sA&cO2O<p,4HfkcO4S:fQ!t5$@0S:g!tT4h!|}&!t]%iQ!sI/!u4&j!sI'bO2S:kg01@US:l!y|$oO2S:mQ!#?:%!w>$n!#3<&!#zc%1?Q1p!}H,o!s/'p!sN'!s\$qg01A=S:rg01AYS:s!t,%f1O3pB0000i272HapB0127S:tQ:qQ:r!si'!t-+pB1!sF$uQ!to%!zM%vQ!td+!#EJ$!td$24!td,w!s/'x!t#&!tO%23!tO,!tI'y!tI0!sk,!tI'z!tI&1!z5${!tI,1UO2Q99!t8'|!s/'}!tA01U!tA5~!ud1V!tA2;0f1Q:eg01B=S;1g01Bc!vx'O2Q:neS;2O1S;3Q:|f4Q!s3%4Q:wf7!s3&5Q:og01CDS;6g01CdS;7O1Q15Q;7O1g01DPS;8!~v$g01DnS;9!s3'ELS;:g01F0S;;!s;'F[S;<g01G:S;=Q;=g01GZS;>g01H:S;?Q11g01HeS;@Q11!#Er$;Ag01IHS;BQ;AO4g01IoS;CO7g01JOQ!t'&Q;>O2S;Dg01K1f0f2!{]$yg01KcS;E!#Ly%yg01LCf0f2O2Q;EO3dg01Lo!t:%f1O3O4S;Fi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q98f0i2;7__arith!s<$;i2<6__sat8!s6$<i2=!s6%6!s6$=i2>!s6%4!s6$>i2?!s6%3!s6$?!s<'@!s<%5!s6$@!sb'A!s<%7!s6$A!t0'B5cstr0!s5$Bi2C4cstr!s4$Ci2D5Hfkc!sC%DQ:eQ!y%$MNO2S;GO4S;HQ97Q9?Q:\!s/$=Q9>Q:fQ:dQ:hQ:iQ:jQ:kQ:mQ:pQ:tQ:uQ:vQ:xQ:yQ:zQ:{Q:}Q:~Q;0Q!yh$Q!ya$Q!yZ$p-0Q11Q;6Q!yV2N4S;IQ11f1O2S;JQ!yV,NRS;K!xL,<Q!yG$Q!yB$O6S;L!sB7Q;:!s=9?!tM$AQ;Bg01OZS;M!xb$QO2S;NO4Q;CO7S;Og01P=S;P!sk7f3O6S;Q!z6$PaS;RQ;=O1Q;OO8Q;DQ;F!yE%!y9%!y0%i2E4__x1!}g$Ei2F4__p!s4%FS;S!v4&17Q94f!'>{%!zE$2S;T!~%-E!s+$FS;Uf0!sJ$!#NJ:@O4S;VO1S;W!#X8?!sN$XO2S;YO2S;ZQ;Wp+01_O!z:%;!yf%!z&%!zF%!zR/!zH/!z>/!z5%!z,%!y|'!yUp!yX8QCS;[!sA$!y^$2O2S;\f1Q!#4E%O4S;]!ym'Q!yh9Q!yc;!xv94O6S;^!z%BN!z%%QaS;_!s7$!#5#$RO2S;`Q!z=&!-NS%2S;aO3!zD+bO7Q!yt+b!yt=!yl'G4__x!-`7$G!yr'c!vQ,17f2Q1Jf0!y%%f!$Ni'Jf1!s9&!s7$!z/4G!z5'd!z5&?Q;WO2S;eQ;X!yI+4!yIqO4S;fQ97Q9CQ:[!s/$AQ9B!y`~!y`%Q!y<]!xv>g01RDS;g!y%%O2Q;BQ;a!xX+hQ;^!x[/h!x[C!xS/!xP/!we$]f0O1f1O2f!xM%Q1]f1O!{y$!xJ;!xG&_Q!#3<$!,y,$S;jQ!s1$p!$iQ$!xOq!x8~!x8d!~3G!x-/k!x'/k!x'[!}U&!}O%!}M$!wyF!#_/%;iO2S;lQ1^Q;i!wvxO4S;m!}>$FQ:Z!s/$DQ9E!#>X~O1Q!#>I+!}DnQ!}?$g01RgS;n!s7$`g01SJS;oQ1TO1O3S;pO2S;q!xW$!#>W+rQ;Q!xZ/r!xZHFS;s!#=z+8u!#=z&7if1!xO6FS;t!$PK$!#m58@O4S;!,s+$S;vQ;up+01W!#=J~!#=Je!xGmQ!}SCg01ShS;wQ;p!x#+x!w|/x!w|Ky!w|+f1Q!#u}$Mf1!#Mx2!w|+z!}J%7iQ;uO2S;{!wb{O4S;|!}9$JQ:Y!s/$HQ9I!wykQ;sQ!zA+c!zA<}!zA&~Q;}p+01S!zA~!zA`Q;yQ!wc/}O2S<0!u+{O4S<1!wZ$MQ:X!s/$KQ9L!uCmSQ!#Iw$MQ;!-G0$S<2Q;Xp+01O!wI~!wIl1?Q;XO2S<3!u+{O4S<4!w@$QQ:W!s/$OQ9P!#:J~!#:J|!#JO$f!#Dc%!#:&'<5!#:&0<5!#5+H!#:#+1JQ1ff0O2!#Q&'f!#:-8!w}&g!~h;<6!#u9$<7Q<6p+01K!#:'~!#:'~!#:'t!w{$!x1%jO2!x'+8!x$/8!x$Rf1!#O-%j!#O#,j!x$>fQ<6O2S<9!wf{O4S<:!|v$UQ:V!s/$SQ9T!#:/wk!zE<!$Oi$S<<Q<;p+01G!#:/~!#:/m<;O2S<=!u+{O4S<>!wZ$YQ:U!s/$WQ9X!wcxl!wc<!$,&%<@Q<?p+01C!wc~!wcp?O2S<A!u+{O4S<B!wZ$]Q:T!s/$[Q9\!#>lv!$'r8!wc$!$T'$S<DQ<Cf~!#7d~!#7d~!#7dvwQ!#P0&Q;oQ1iO1!#`0+<E!#7l-E!#JtI<!#7o0Mf0!$XH'Mf1!#t[2!#J{&<G!#As'<CO2S<H!wqxO4S<I!zD$aQ:S!s/$_Q9`!#32wq!zM<J!#32%KQ<Jfz!#3/~!#3/nJO2S<L!u%xO4S<M!wT$eQ:R!s/$cQ9d!w]xr!w]<!$;y%<OQ<Nfv!w]~!w]pNO2S<P!u%xO4S<Q!wT$iQ:!s/%gQ9h!w]xs!w]<!$=v%<SQ<Rfr!w]~!w]pRO2S<T!u%xO4S<!#@v$mQ:P!s/$kQ9l!w]xt!w]<!$Al%<WQ<Vfn!w]~!w]p!u%$X!u%xO4S<!#]C$qQ:O!s/$oQ9p!w]xu!w]<Z!w]&[Q<Zfj!w]~!w]pZO2S<\!u%xO4S<!$:9$uQ:N!s/$sQ9t!#EXwv!w]<!,t_$S<_Q<^ff!w]~!w]a<FQ!#Bh-^O2S<`!u%xO4S<a!wT$vQ:M!u7l11!#oa$TOS<bQ;7g01ToS<cg01U[S<d!sD%VDS<e!s1&m!s-%WNS<f!$$6&<gg01WlS<h!sC%XUS<ig01Y4S<j!sH%kO3S<lQ!sH$Q<jO2S<mO3g01YSS<nO2S<o!#I@&O3S<p!#w]N!#lnCZ?S<q!#wH,<r!#Hv+!#qjH!$Z\$!%+[%f0f1!%AT&f1f!$Fb'!#w<-f0!$I-+<!,|:AS<s!$N49!{r$tfb!ydsS<u!yb$yQ:L!s/$wQ9x!#6xup+02!%$p$!s0$p+01g!#6b~!#6bl!t~$!u,~DO!#h`$}Q:K!s/${Q9|!#6cw!$kDD!y|$vO3S<!%=M$S<xQ<wfZ!wp~!wp`!#UO~!#UOH22!#UO/y!#UO-y!#f=UMf!+Uc$S<z!#UO&!s5%{!#fC;?Q<wO2S<|!wqx!z\%:2Q:J!s/$0Q:1!z\uJ!$ZR0!zB%}Q;YO2S<~Q<}fV!#34~!#34`cQ!$:`,<}O2S=0Q;X!u+%!$0<s!wL$9Q:I!s/$5Q:8!s/$3Q:4!|en!s%e!}Ot!$6R<!$B<O5O6S=1!s[R6O6S=2!s[R7O6S=3!s[R8O6S=4!s[R9O6S=5!s[R:O6S=6!s[R;O6S=7!s[R<O6S=8!s[R=O6S=9!s[R>O6S=:!s[R?O6S=;!s[R@O6S=<!s[RAO6S==!s[RBO6S=!$JbRCO6S=?!s[RDO6S=@!s[REO6S=A!s[RFO6S=B!s[<!s=QO!t4;GO6S=CO7!sF;HO6S=D!sF=IO6S=EO7!s$KQ!$TbF!#>9-i2H4__p!$Mr$Hi2I4__p3!s4$Ii2J4__p4!s4$Ji2K4__p5!s4$Ki2L4__p6!s4$Li2M4__p7!s4$Mi2N4__p8!s4$Ni2O4__p9!s4$Oi2P5__p1!$`p$Pi2Q!s5$!$V0$Qi2R!s5$!t]%Ri2S!s5$!t^%Si2T!s5$!t_%Ti2U!s5$!t`%Ui2V!s5$!ta%Vi2W!s5$!tb%Wi2X!s5$!tc%Xi2Y!s5$!td%Yi2Z5__p2!td%Zi2[!s5$!td%[i2\!s5$!td%\i2]!s5$!td%]!#:7U!s%5!#B]+7f2Q17f3Q17f4Q17f5Q17f6Q17f7Q17f8Q17f9Q17f:Q17f;Q17f<Q17f=Q17f>Q17f?Q17f@Q17fAQ17fBQ17fCQ17fD!$sq+94fEO2fFO2fGO2!s$KQ!$ZS6!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]f0!$u@/;!/Pt&S=F!$u@NA!$sY$S=G!%4:EAO4S=H!$u]$=I!$u];S=J!$]:9!sg$!%I[4=F!%Z|'Q;u!$x6$=L!s7&<!%IiX!uO+M!uO,=I!$v,;S=NQ=!%Ioa@O4O3S=O!%4n1=OO2S=P!%4qG@O4S=QO2S=RQ1MQ=!%Iu$S=S!zP,S=TQ29Q=LO!%;+J!w<$UO3S=!-`b&=KO2S=!$|&+=X!t}$7!#J,2=YQ24!u+%=0Q<~O2S=ZQ17Q<|Q<xO2S=[!uH,!&r?7!uH%!+BT%=\!uE$O2S=]!xL'tQ<sO3S=^!s}$`Q<_O2S=_!s4$\Q<[O2S=`!s4$XQ<WO2S=a!s4$TQ<SO2S=b!s4$PQ<!w+$c!s4$LQ<!uW$d!s4$HQ<DO2S=e!s4$AQ<@O2S=f!s4$=Q<<O2S=g!s4$9Q<7O2S=h!s4$3Q<!ty$i!s4$0Q;!uu$jQ17Q;{Q;vO2S=k!s4$lQ;jO2S=l!s4$eQ;ZO2S=!%,-$!$q}$A!$Z'$=nO2S=o!v&$!%+q%=pO2S=qQ=Yp+02=OI!#L&p!#Ke~!#Ke~!#Kex!#KJ<!#K/<!#Jl<!#JQ<!#J6<!#Is<!#IX<!#I=<!#Hz<!#H_<!#HD<!#H%<!#Gf<!#GK<!#G0<!#Fm<!#FR<!#F7j=CQ<yO7Q=DO7Q!#E>W!#\QKB012H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#C0~!#C0|fEQ<z!#C0U!#`=6!s+$!#C0~!#C0H=TQ=X!#8Z%=YO2Q=ZQ=[Q=]Q=^Q=_Q=`Q=aQ=bQ=cQ=dQ=eQ=fQ=gQ=hQ=iQ=jQ=kQ=lQ=mQ!#8x|O4Q:7!#8}~!#8}PQ!#rQ%!s%$<bQ;7Q<cQ<d!s5$!#tv$i!s%'jO1O1S=rO1S=sO2S=tQ<lO3Q<nO2!#u-+!#9i+!$yQ$!s+5IQ11f3O2S=uf4!$yc+!s202!s2-!sqC4O2S=v!sq<!s2:O4!#;XAg01ZfS=w!#5N8!#jj?MQ11Q21O2Q<q!$zO&SQ2!0:o$!#jo$O6S=x!#S\+!#=&O=2!sW;!sy/bO8O7S=y!t3[!#=#~!#=#~!#=#~!#=#~!#=#Q=C!s@<D!s@<E!s@;!#[m9JO6S=z!su<y!s^;KO6S={!#>,D!s$'!zt1!$Z{HGi2^4__x!#X}$^i2_4__x!#Zb$_!s+$!#>[~!#>[F!#75T!s%2Q!#7D-!$&i$2f3O3g01[JS=|!#SK'f5!sE&3f4O3Q!s@,Jf!%KN$Rf3O!%e40!#?2hfEQ17fFQ17fGQ17fHQ17fIQ17f!%Z}%f!%Mf%f4f5!th2!%g9%f!#V@%}!tk'fKO2!s$KQ!s]'!s+2!$,z'!s+$^!s+$_!s+$!#@;~!#@;E!#\?1=!%RY'=~!#\?NB!%iPK!+@N%2S>0!%Rp<!#\68BO4S>1!%QV,>!%Uj&=~!#\9+!#]A$3S>!$2L%!$bM9AO4S>4!#\SW!uc4>0!%SW<!u#/Q!#\MUAO4O3S>5!#\M1>5!%j=I!u^$!,Lv%>!/cW&O2O2S>7O2S>8!si+!%Z,2=UO3S>!,K#%>9Q=!%}G$>:!#X0,|!sV4!&73%>!,J]&S><Q!#[sA!tq$!&6S%>=!#[s&>>!x-'x!s[:!z%-v!s~<?!%^5C>@!uG,>!&6j%>?!%w3&>!%WP,!$Ej8!t5$!&5R%>!&5R&S>C!s^-t!s^<!'6y%>D!s^+E!s^-s!s^<!+84%>F!s^+G!s^-r!s^<!+6a%>!0T9&S>I!s^-q!s^<J!s^&J!s^+K!xu-m!s^<L!s^&L!vn+M!t>-l!s^<!,97%>N!t>+O!s^,>!-cn%>4!sD+P!t\'!%kZ:!s|$Q!{3&Q!&&\&>R!u<,=!+8H%=!%l^%>SO!|l-!%%|8!s|$!+00%>T!t\+U!s^,=!w8&=!w8,V!tB'!/oh>!t++WO1S>!,1f%>X!&//&>Y!wE-WQ!sL%Z!sL&Z!}b+[!sL-A!sL&!#em%>!#em'>]!u{-!&-Z%=!/<A&S>^Q2:Q=HQ=KQ=Vf=f!ti$>OM!#Q?p!%Wv$!$0C%<Q:HQ::!#QN~!#QNZ!$Fe-!#O[$\f1Q=u!#N~CQ!#Ny\!0u4&2S>_Q<qQ;A!#Nt+>`!#MgC!s=9!s_/!$<8A<qQ!%L%%aQ>_!$<3+>aO8S>b!#O8Z!#em~!#emG!s=;!%V8CQ>_!uz+cQ=6O!#PC<!#P]~!#P]~!#P]~!#P]~!#P]7>bQ=z!#O]D!s$,!{9+>a!#OgL!s+$^!s+$!#OQ~!#OQ~!#OQ6@!#M<'S>dQ1D!s5-e!#Ol&Q1Yf3f4O2O3S>f!#On/!#gQ7!#9g'f4O2S>gf:O2Q!#OWo!#OM&!&F<$>h!u+-i!#QS&Q1Yf4f5!u+%j!sE%f!+P8%!s$IQ!s]'!#OVE!#OP~!#OPH>8Q17Q>^Q29Q>!'<sK2B!&;6,>1O!#Tf,S>kQ>:Q><Q>>Q>@Q>AQ>CQ>EQ>GQ>IQ>KQ>MQ>OQ>PQ>RQ>SQ>UQ>VQ>YQ>[Q>]Q=KQ=JQ=Gf=fO!#?<$L!#?<vQ97Q:>Q:GQ:=!#{a~!#{aW!s%2!#ik2e!s+$g!#it2=sO1S>lO1S>mO1!{$%nQ<k!#iv%S>o!sp&!s/+!sy;>m!sd%pQ=t!sd+q!s[ClO2S>rO3Q<m!s[+s!tA'!s/'<!tS+q!t\3!te5>n!t&&=rO2S>!tZ,u!sY'u!sY4pQ!tR%!sN$v!tD3!sN0!sv,w!sv'!s/+v!t03>u!#mW+!s$E!#my>!#lM$f6!#m8/5O2f6!#li-!#mvC=v!sW/!s203!#nG;6!t51!s2;!#n:E!#<F;`g01[g!sY9!#FVHeO1S>x!#nY1>x!#nY,!spH!195'!1:<&!1'5$!#GT07O7S>y!#GVZy!#>S/S>z!#FvZ!#nn~!#nnG!x<;cQ=9!#FI=!#ES~!#ES~!#ES~!#ESE!#no={!wh<!#o-8LO!$U\RM!sX=>z!s[;NO6O7!s$O!#GUb_i2`4__x!$Ki$`i2a4__x!$Kh$!&1H$!$0#~!$0#~!$0#9!s%27Q>d!1Mj+3f5O3Q>hO2!#\o$>e!sB,4f6O3Q1E!#ES$!#H8,!#pH:!sg$gf=!#H-$!#pPbfKQ17fLQ17f!&L7&>i!tl,5!1bx$F!#GA/fNO2!s$O!#GzN!#pR$`!s+$a!s+$!$1s~!$1sN>7Q>2Q!#GFa2:Q>4!#_b&NQ=Mf=fK!#GO$P!#GO{@Q:Ff9!s1$AQ:E!%$Fn!$CMU!$rCE@Q11Q23!%YR+>{!#4?+{!#4;B!}7$Mf0!&=O&f!sr%!z5/f0Q=PfBO2!w:q!w%$CQ:D!$}\s=SQ=QfA!$}M~!$}Mg=R!tvx!#FR$!s$,S>|!s93!s$5S>}O4Q17Q9:Q:]O2!'HY$f0O6p+01hf2O6i2b2Hh!yM$bf0O!'2f,kQ1AQ83O1O3S>~!&v$-!&a>+A!&]?$?0Q96Q!&^v-?0O2S?1Q1MQ?!&jo%?2O2S?3Q!&JP$?1Q?2!$wqs=pQ=np+01c!y>~!y>jo!ty{O4S?4Q!xi'!w8$!xi8!xc,n20!#y8$10211000!s'$i2c2He!sL$c!y11e!'M^%<Q81Q82Q!&|O&!&|?&Q1=Q!&gS4!&g>~!&g>4Q1!#|m%1!#|m'?5!&g=I!uj$6S?!{:$!&fi$!&e~$!&eP$!&e/$!&dL$!&d'$!&cH$!&be$!&b&$!&aG$!&`d$!&`%$!&_F$!&^c$!&^$$!&]E$!&\Q0Q<fQ1dO1S?7O2S?8!|P$7!|P&9O2S?:Q:LO2S?;O2S?<O2S?=O2S?>O2S??O2S?@O2S?AO2S?BO2S?CO2S?DO2S?EO2S?FO2S?GO2S?HO2S?IO2S?JO2S?KQ!&Fb'?JQ!&9]'?IQ!&/H'?HQ!%}8'?GQ!%x_'?FQ!%tH'?EQ!%jS'?DQ!%ez'?CQ!%aI'?BQ!%Z-'?AQ!%U['?@Q!%Q0'??Q!%L]'?>Q!%H2'?=Q!%C_'?<Q!%?4'?;Q!%8\$!v?$!s/$8Q?9!}nm!#=~2!#Vj$!#>'+!#=l?q!%p@+?7!#U],!#=\8Q?8f0!~sqQ;GO4Q!#9'G?L!#9''1!{_~!{_&?5!{6$!s$CS?M!#4sAQ!#:C&!#4+/?0Q!}}%?3Q?KQ?4Q!uU'?3Q!szD!#5o8!#5i+!sF9Q!#l{,!s{$O2!'2f%!''}&!sH/!&Kw;1oO4S?NO1S?!1X^%?O!&L#>!sV%PO2S?Q!t32!$&t+!sv%R!sv&R!0sJB!s}+SO1!sK'c!sK:!sH&!#>A'!+1y%?P!uk5!$-P9!t9%!1U-%?T!/W&B!sX+U!tk,l!tkI!$1U7!ss%!$+\%?!-:q/C!$2g8!t$-C!$3i8!sH1s!sHDt!sHDu!uXJv!uX<!-;`%?W!'E3H1o!$9N-?WQ!+u9Gp+01d!tb3!+QTD!to$XO3S?!,3o%?Y!'/iC!sV%!$2H%?ZQ!{e1!sY+7!sY4!':o%?[!'/i3?!-=h$S?\!#sY$7yQ7g!$Hk/!sR-P!$DO&?]!$DON0!$DO5!'[B$2S?^!$D8<7f!$y-3?]Q1<Q?\!t`'U!$CKW!t_4?^!$CK<!tT3!'pFRoO4O3S?!+'82?!+'8DoO!+s:5!s$E!'=51!'X26!'oX9`!'oX9d!'oX9h!tt%5O5O5S?`O4S?aO1S?!'?T%?b!#8T9!sL%c!{-&!-7n<Q!sz%dO2S?eO!#88;!st$f!st&f!#88B!s{&g!#86=!sI$!#842!'A>%?!0I#I!t5&!'oH%?h!#82B!sV&i!#80=!te7!#8-4!so&!'A<%?j!#8+B!s|/!#8&6!sF2s!sFBt!sFBu!uLHv!uL:!'qo%?k!#7xE!sY$!#7v,kQ!,-1Z!tq8!#81@!t~&lO3S?!'r>%?m!#8/D!sV$n!yJ&nQ?!-7e7!#8/0!sY$!&vL%?!,,c4?g!#8/%pO!$+bF!~x:a!~x:e!~x:i!#6e$!~x&q!'Ak?Q?qO4S?rO!'Ai:?!-8w&S?s!#9nJ!s{$O!#9l2!~l7!-tu%2S?t!#:%<?r!#:%4sQ1<Q?p!ts'i!#:%S!tr6?t!#:#<?!,-;]!{$%3S?u!#9}2u!#9}?!{`&O2!s$Se!+&F6?`O4ei2d3HagpB012di2e3Hpl!s3$ef1f0O2!#K1'0012!s/&i2f1!#sF$fi2g3Hpt!s3$g!sX=!sS'h3Ho!t,%h!sS+1!sS;i3Hi!sS%i!sSEj3Hao!s3$j!sS'1!sS<k3Hn!sS%k!t$El3Hai!s3$l!sSEm4Her!#Zg$m!sTEn4Hsk!sT%n!sTEo3Hsk!s3$o!sSEp3Hrs!s3$p!sSEq4Hstr!s4$q!sTEr3Hlv!s3$r!sSEs3Hp!#yn$s!sSEt3He!w^%t!sSEu3Hs!z7%u!sSEv3Hhw!s3$v!sSEw4Hdi!v,%w!sTEx4Hwn!tW%x!sTEy3Hsz!s3$y!sSEz3Hfd!s3$z!sSE{3Hm!sS%{!sSE|4Hpo!y6%|!sTE}5Hnex!uZ%}!sUE~5Hhav!#fA$~!sU?212fi304Her!w5$3!si%b!s+$c!s`+!#3U9fBf0!#Y+%f!sRCi313m!2P/$31!sS%i321x!tf1132!sX+!s+$5!u47!sL46!sLCi333Ho!}r$33i343!uf'!$tB$3i351g!s7$5o").
Qed.

(** The invariant at the first point inside the frame: after the prologue's stores, at the entry's runtime, state
    and handle. *)
Lemma vp_enter : forall (Σ : rts RT) (c : Cl) (s : St) (m m1 : mem) (lo : Z) (sp tp : word) (g : G)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j0 j1 j2 : list byte),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 128 <= bv_unsigned sp ->
  gzf s m (addr (g_self g)) (Some g) -> api_ok (Some g) -> g_mode g = GZ_WRITE -> wr_ok s (g_fd g) -> errno_cellA m ->
  munch [(bv_unsigned sp - 128, bv_unsigned sp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  VPI 0 Σ Σ c s s m m1 lo sp tp g g ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Proof.
  intros Σ c s m m1 lo sp tp g ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j1 j2
         Henv HART Hcall Hlo128 Hf Hapi Hmw Hwok Hec MU1 WM1 MI1 FR1.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo HART Hsp0 MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU1 WM1). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 (owned (Some g)) sp (wz (bv_unsigned sp + -128)) tp lo Henv0 ltac:(rewrite Esp; lia) MUo
                WM1 MI1) as Henv1.
  destruct (Lown c s m m1 (owned (Some g)) sp tp lo Henv0 MUo WM1 MI1) as [_ Hfr0].
  pose proof (Lstk _ _ _ _ _ _ _ Henv1) as STK1. rewrite Esp in STK1.
  destruct (Hapi g eq_refl) as (Hsrc & _).
  unfold VPI, VPG.
  split; [exact (conj Henv1 (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd)))))|].
  split; [exact (Lmono c s s m m1 sp sp [] ERRNO_IV Hfr0 (Z.le_refl _) (fun _ _ => I))|].
  split; [exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Hf Hsrc Hk0)|].
  split; [exact ART1|]. split; [exact MI1|]. split; [exact STK1|]. split; [exists j0, j1, j2; exact FR1|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact (live_keep_refl _ _ _)|].
  split; [exact Hapi|]. split; [reflexivity|]. split; [exact Hmw|]. split; [reflexivity|].
  split; [lia|]. split; [lia|]. split; [exact Hwok|].
  split; [exact (sz_keep_refl (Some g))|].
  apply (errno_munch m m1 _ Hec MU1 WM1). cbn [disjoint_from]. split; [| exact I]. unfold TP_A in *. lia.
Qed.

(** The invariant after a callee's return (its post's env, frame and runtime facts), at the handle [g2] it leaves;
    [X] is the callee's client footprint ([] or ERRNO_IV). *)
Lemma vp_callback : forall (P : Prop) (U U' : Z) (X : list (Z * Z)) (Σ Σc Σ2 : rts RT) (c : Cl) (s st st2 : St)
    (m mm m2 : mem) (lo : Z) (sp tp : word) (g0 g1 g2 : G) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word),
  VPG P U Σ Σc c s st m mm lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  lo + 128 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> TP_A < lo ->
  (forall y, outside ERRNO_IV y -> outside X y) -> (forall y, TP_A < y -> outside X y) ->
  env c st2 m2 (owned (Some g2)) (wz (bv_unsigned sp + -128)) tp lo ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ2)) (owned (Some g2)) ->
  incl (cl_live c) (rt_live RT Σ2) -> incl (cl_frames c) (rt_frames RT Σ2) ->
  (length (rt_live RT Σ2) <= length (cl_live c) + length (owned (Some g2)))%nat ->
  frame c st st2 mm m2 (wz (bv_unsigned sp + -128)) X ->
  ART RT Σ2 m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -128) ->
  rt_frames RT Σ2 = rt_frames RT Σc -> rt_sp0 RT Σ2 = rt_sp0 RT Σc -> rt_vsh RT Σ2 = rt_vsh RT Σc ->
  live_keep addr (rt_live RT Σc) (rt_live RT Σ2) (owned (Some g1)) (owned (Some g2)) ->
  gzf st2 m2 (addr (g_self g0)) (Some g2) -> api_ok (Some g2) ->
  g_mode g2 = g_mode g1 -> g_fd g2 = g_fd g1 ->
  gz_used g2 <= gz_used g0 + U' -> x_pos (g_x g0) <= x_pos (g_x g2) -> sz_keep (Some g1) (Some g2) ->
  errno_cellA m2 ->
  VPI U' Σ Σ2 c s st2 m m2 lo sp tp g0 g2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Proof.
  intros P U U' X Σ Σc Σ2 c s st st2 m mm m2 lo sp tp g0 g1 g2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         HW Hlo128 Hsp63 HTP HX1 HX2 Henv2 Hlive2 Hcl2 Hcf2 Hbd2 Hfr2 ART2 MI2 STK2 FRS2 SP2 VS2 LK2 Hgzf2 Hapi2 Emd2
         Efd2 Hu2 Hx2 Hszk2 Hec2.
  destruct HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & (j0 & j1 & j2 & FR1)
                  & FRS1 & SP1 & VS1 & LK1 & _ & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof STK1 as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  unfold VPI, VPG.
  split; [exact (conj Henv2 (conj Htp (conj Hlive2 (conj Hcl2 (conj Hcf2 Hbd2)))))|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ X ERRNO_IV Hfr2 ltac:(rewrite Esp; lia) HX1))|].
  split; [exact Hgzf2|]. split; [exact ART2|]. split; [exact MI2|]. split; [exact STK2|].
  split.
  { exists j0, j1, j2. apply (rw_cells_agree_nw bsegs mm m2 _ _ FR1). intros y Hy.
    eapply Labove; [exact Hfr2| rewrite Esp; lia|]. apply HX2. lia. }
  split; [rewrite FRS2; exact FRS1|]. split; [rewrite SP2; exact SP1|]. split; [rewrite VS2; exact VS1|].
  split; [exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK2)|].
  split; [exact Hapi2|]. split; [rewrite Emd2; exact Emd1|]. split; [exact Hmw0|]. split; [rewrite Efd2; exact Efd1|].
  split; [exact Hu2|]. split; [exact Hx2|].
  split; [rewrite Efd2; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 Hwr1)|].
  split; [exact (sz_keep_trans _ _ _ Hszk1 Hszk2)| exact Hec2].
Qed.

(** ERRNO_IV lies below any address above the thread pointer. *)
Lemma vp_out_errno : forall x, TP_A < x -> outside ERRNO_IV x.
Proof. intros x Hx. unfold ERRNO_IV. cbn [outside]. split; [lia| exact I]. Qed.

(** gz_error, gz_init and gz_zero by their contracts (GzLibContractsB, GzWriteContractsB): their entries, their
    stacks, fake frames and live chunks within gzvprintf's. *)
Hypothesis Hpce : pc_of FGz_error = VP_ERR.
Hypothesis Hpci : pc_of FGz_init = VP_INIT.
Hypothesis Hpcz : pc_of FGz_zero = VP_ZERO.
Hypothesis Hstk_e : 128 + stack_of FGz_error <= stack_of FGzvprintf.
Hypothesis Hstk_i : 128 + stack_of FGz_init <= stack_of FGzvprintf.
Hypothesis Hstk_z : 128 + stack_of FGz_zero <= stack_of FGzvprintf.
Hypothesis Hfks : (fk_of FGz_error <= fk_of FGzvprintf)%nat /\ (fk_of FGz_init <= fk_of FGzvprintf)%nat
                  /\ (fk_of FGz_zero <= fk_of FGzvprintf)%nat.
Hypothesis Hlvs : (lv_of FGz_error + lv_of FGz_init <= lv_of FGzvprintf)%nat.
Hypotheses (HPHI0 : 0 <= PHI0) (Hcri : 0 <= cr_of FGz_init) (Hcre : 0 <= cr_of FGz_error).
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis Hdblen : forall d, (length (dblocks d) <= 6)%nat.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 6)%nat.
Hypothesis HINIT : gz_init_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                     cl_live cl_frames RT nstep fk_of cr_of lv_of phi PHI0.
Hypothesis HZERO2 : gz_zero_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.

(** The model from the skip test on. *)
Definition vp_skp (g : G) (fmt : list Z) (args : list gz_arg) : M St (option G * Z) :=
  gbind gops (gz_seek_pending gops gfuel g) (fun y => let '(g1, r1) := y in
    if r1 =? -1 then gret gops (Some g1, g_err g1) else vp_mid g1 fmt args).

(** From the skip test [VP_S] (the buffers allocated): no skip pending, or gz_zero(state) by [HZERO2] (it cannot
    fail once the buffers exist); then [vp_from_v].  The credit is the handle's potential (the seek's zeros in it),
    gz_comp's [KC] and the text's. *)
Lemma vp_from_s : forall (CP : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 g : G)
    (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z) (Fm VA : Z)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x6 x7 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzvprintf <= FRAMES_MAX)%nat ->
  CP <= rt_credit RT Σ ->
  gz_room (Some g0) GzPrintf.SN_TEXT_MAX ->
  IcptSnB.fmt_inA bsegs m Fm VA fmt -> GzPrintf.vargs bsegs m (bv_unsigned sp) VA slots args ->
  IcptSnB.vsn_placeA Fm VA fmt slots args ->
  (IcptSnB.fmt_atA bsegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k) ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n)
    ((Fm, zlen fmt + 1) :: IcptSnB.str_bufs slots args) ->
  gvsnprintf gops fmt args = Some out -> IcptSnB.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  VPI 0 Σ Σc c s st m mm lo sp tp g0 g ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  g_size g <> 0 ->
  rt_credit RT Σ - CP + (gz_Phi C KC phi g + KC + (C + KC) * zlen out) <= rt_credit RT Σc ->
  Z.of_nat (length (rt_live RT Σc)) <= LIVE_MAX ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz ((addr (g_self g0) + 120) ≫ 3 + SHB))
                 (wz (addr (g_self g0))) a0 a1 a2 a3 a4 a5 a6 a7 (wz VA) (wz Fm) x4 (wz (addr (g_self g0) + 40)) x6 x7
                 (wz (addr (g_self g0) + 120)) (wz SHB) (wz ((addr (g_self g0) + 40) ≫ 3 + SHB)) x11
                 t3 t4 t5 t6)
            F (wz VP_S) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (vp_skp g fmt args) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP Σ Σc c s st m mm lo g0 g fmt args slots out Fm VA PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
         s11 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x6 x7 x11 t3 t4 t5 t6 F fc
         Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsz CR LVM LV
         Hfc HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & _
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo128 : lo + 128 <= bv_unsigned sp) by (clear - Hlo Hstk_rt; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -128) mod 16 = 0).
  { replace (bv_unsigned sp + -128) with (bv_unsigned sp + (-8) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  assert (LOWc : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact Hsp0).
  assert (Hmw : g_mode g = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct (Hapi1 g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroomg & Hsin & Hmsg & Hout & Hflat & Hszw).
  pose proof Hgzf1 as Hgc. destruct Hgc as [[Hfile Hrel] Hok]. cbn in Hfile.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (OLn : 0 <= (C + KC) * zlen out) by (apply Z.mul_nonneg_nonneg; [clear - HC HKC; lia| unfold zlen; lia]).
  remember (addr (g_self g0)) as A eqn:EA.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Hfile in Xl. exact Xl. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & _).
  pose proof (af_sp0_range RT AF Σc mm ART1) as SP0Rc.
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  rewrite <- Hfile in HA8.
  assert (HAh : A + 248 < 2 ^ 47) by (clear - HAe SP0Rc; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _ & Hfld & _).
  pose proof Hfld as (_ & _ & _ & _ & _ & Q6 & _). subst skip.
  unfold vp_skp, gz_seek_pending.
  destruct (Z.eqb_spec (g_skip g) 0) as [Esk|Esk].
  - (* no skip pending *)
    change (negb true) with false. cbv iota. rewrite gbind_mbind, gret_mret. apply (implMA_mret_bind nstep obsF).
    cbv beta iota. change (0 =? -1) with false. cbv iota.
    assert (Hskp0 : gz_skp g = 0) by (unfold gz_skp; rewrite Esk; destruct (g_seek g =? 0); reflexivity).
    assert (CRv : rt_credit RT Σ - CP + (gz_PhiN C KC phi g + KC + (C + KC) * zlen out) <= rt_credit RT Σc).
    { assert (E : gz_Phi C KC phi g = gz_PhiN C KC phi g).
      { unfold gz_Phi, gz_pot, gz_pend, gz_PhiN. rewrite Hskp0. ring. }
      rewrite E in CR. exact CR. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w4n RT AF A) with (seek := g_seek g);
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact Esk | exact MI1]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (b0 & b1 & ->) & HA2). clear HA2x.
    subst A.
    exact (vp_from_v CP Σ Σc c s st m mm lo g0 g fmt args slots out Fm VA PMc mo0 c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 rr t0 t1 t2 b0 b1 a2 a3 a4 a5 a6 a7 x4 x6 x7 x11 t3 t4 t5 t6 F fc Hfdo Hms Henv HART Hcall Hlo
             Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsz Hskp0 CRv LVM LV Hfc HA2).
  - (* a skip pending: gz_zero(state) *)
    change (negb false) with true. cbv iota. rewrite gbind_mbind.
    assert (Eskp : gz_skp g = g_skip g).
    { unfold gz_skp. rewrite (gz_ok_seek g Hgok).
      destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; [exfalso; exact (Esk E)| reflexivity]. }
    assert (Ecz : cr_zero C KC phi g = gz_Phi C KC phi g).
    { unfold cr_zero, gz_PhiN, gz_Phi, gz_pot, gz_pend. rewrite Eskp. ring. }
    assert (Hrm : x_pos (g_x g) + g_skip g <= POS_MAX).
    { pose proof (Hroom g0 eq_refl) as Hr0. pose proof (gz_used_ok g Hgok) as Eu. rewrite Eu in Hu1.
      unfold gz_used in Hu1. unfold GzPrintf.SN_TEXT_MAX in Hr0. clear - Hu1 Hr0. lia. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w4z RT AF A) with (seek := g_seek g);
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact Esk | exact Hskip
              | exact MI1]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (b1 & ->) & HA2). clear HA2x.
    pose proof (HZERO2 g A ltac:(clear - Hskip Esk; lia) Hmw Hrm Hfresh Hmsg Hout Hsrc Hroomg Hsz) as HZ.
    rewrite Hpcz in HZ.
    destruct Hfks as (Hfke & Hfki & Hfkz).
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    + exact HZ.
    + exact (conj Henv1 (conj Htp (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))).
    + split; [split; [exact Hgzf1| reflexivity]|]. split; [exact Hwr1| exact Hec1].
    + constructor.
    + rewrite Esp. clear - Hlo Hstk_z. lia.
    + rewrite Esp. exact E16.
    + exact Hfc.
    + exact (pin_fdfs_only PMc mo0 Hfdo).
    + exact (pin_mat_stable PMc mo0 Hms).
    + exact ART1.
    + split; [rewrite Esp; exact STK1|]. split; [exact LOWc|].
      split; [rewrite Esp; unfold RT_STACK; clear - Hlo Hstk_rt; lia|]. split; [rewrite Esp; clear - Htop; lia|].
      rewrite Esp. exact E16.
    + rewrite Esp, (rt_ceil_vsh RT Σ Σc VS1). clear - Hceil. lia.
    + rewrite FRS1. clear - Hfk Hfkz. lia.
    + rewrite Ecz. clear - CR Hcr OLn HKC. lia.
    + change (Z.of_nat 0) with 0. clear - LVM. lia.
    + exact HA2.
    + intros [g1 r1] st2 cf2 (Σ2 & HAs2 & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
      cbv beta in CR2. cbn [fst] in CR2.
      destruct (asta_eq RT Σ2 _ _ cf2 HAs2) as (ms3 & (Hpost & Haft) & HC3).
      destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                         -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
      destruct Haft as (ART2 & MI2 & STK2). rewrite Esp in STK2. cbn [ms_mem] in ART2, MI2, STK2.
      destruct HR2 as (((Ea0 & Hgzf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hu2 & _ & _ & Hx2 & Hr0 & Hsz2 & _ & Hszr
                       & Hai2 & _ & Hec2).
      cbn [fst snd] in Ea0, Hgzf2, Hfresh2, Hmsg2, Hout2, Hwb2, Hu2, Hx2, Hr0, Hsz2, Hszr, Hai2, Henv2, Hlive2, Hbd2,
                       LK2.
      rewrite gzw_wz in Ea0. subst e0.
      pose proof (Hszr Hsz) as Er1. subst r1.
      destruct (Hr0 eq_refl) as [Exp2 Esk2].
      replace (ret_pc (wz VP_RZ)) with (wz VP_RZ) in HC3 by (symmetry; apply ret_pc_even; unfold VP_RZ; lia).
      cbv beta iota. change (0 =? -1) with false. cbv iota.
      destruct Hwb2 as (Emd2 & Efd2 & Hsr2 & Hsi2 & Hsw2).
      destruct (Hsr2 Hsrc Hroomg) as [Hsrc2 Hroom2].
      assert (Hmw2 : g_mode g1 = GZ_WRITE) by (rewrite Emd2; exact Hmw).
      assert (Hsz2n : g_size g1 <> 0) by (rewrite (Hsz2 Hsz); exact Hsz).
      assert (Hapi2 : api_ok (Some g1)).
      { apply api_of_wA; [exact Hmw2| exact Hfresh2| exact Hmsg2| exact Hout2| exact Hsrc2| exact Hroom2
                         | intros Hn; exfalso; exact (Hn Hai2)| exact (Hsi2 Hsin)| exact (Hsw2 Hszw)]. }
      assert (HW2 : VPI 0 Σ Σ2 c s st2 m m2 lo sp tp g0 g1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
      { subst A.
        apply (vp_callback (api_ok (Some g)) 0 0 ERRNO_IV Σ Σc Σ2 c s st st2 m mm m2 lo sp tp g0 g g1 ra s0 s1 s2 s3 s4 s5
                 s6 s7 s8 s9 s10 s11 HW Hlo128 Hsp63 HTPl (fun _ Hq => Hq) vp_out_errno Henv2 Hlive2 Hcl2 Hcf2 Hbd2 Hfr2
                 ART2 MI2 STK2 FRS2 SP2 VS2 LK2 Hgzf2 Hapi2 Emd2 Efd2).
        - pose proof (gz_used_ok g Hgok) as Eu. clear - Hu2 Hu1 Eu. lia.
        - clear - Hx1 Hx2. lia.
        - apply sz_keep_of; [exact Emd2| exact Hsz2| intros E; exfalso; exact (Hsz E)| exact Hx2].
        - exact Hec2. }
      assert (Hskp2 : gz_skp g1 = 0) by (unfold gz_skp; rewrite Esk2; destruct (g_seek g1 =? 0); reflexivity).
      assert (CRv : rt_credit RT Σ - CP + (gz_PhiN C KC phi g1 + KC + (C + KC) * zlen out) <= rt_credit RT Σ2).
      { assert (E : cr_back C KC phi g1 = gz_PhiN C KC phi g1).
        { unfold cr_back, gz_Phi, gz_pot, gz_pend, gz_PhiN. rewrite Hskp2. ring. }
        rewrite E, Ecz in CR2. clear - CR CR2. lia. }
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
                (asta_pin RT Σ2 _ _ cf2 HC3)).
      { intros ms <-. eapply (vp_w5s A); first [exact MI2 | exact HAp0 | exact HA8 | exact HAh]. }
      intros c4 HA4x. destruct (ASTA_unpack RT Σ2 _ _ c4 HA4x) as (ms4 & (b1' & ->) & HA4). clear HA4x.
      subst A.
      exact (vp_from_v CP Σ Σ2 c s st2 m m2 lo g0 g1 fmt args slots out Fm VA (fun _ => True) (cfg_model cf2) c4 ra sp gp
               tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz VP_RZ) v0 v1 v2 (wz 0) b1' e2 e3 e4 e5 e6 e7 x4 x6 x7 x11
               v3 v4 v5 v6 FF2 fc2 fdfs_only_true mat_stable_true Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva
               Hpl Hlit HBs Hgv Hsh Hol HW2 Hsz2n Hskp2 CRv ltac:(clear - LVM LV2; lia) ltac:(clear - LV LV2; lia) Hfc2
               HA4).
Qed.

(** The model after gz_error. *)
Definition vp_rest (g : G) (fmt : list Z) (args : list gz_arg) : M St (option G * Z) :=
  gbind gops (if g_size g =? 0 then gz_init gops g else gret gops (g, 0)) (fun x => let '(gi, r0) := x in
    if r0 =? -1 then gret gops (Some gi, g_err gi) else vp_skp gi fmt args).

(** From gz_error's return [VP_RE]: nothing allocated: gz_init(state) by [HINIT] (-1: the handle's err, to the
    caller); then [vp_from_s].  The credit: gz_init's part twice (gzflush's form), the potential, [KC], the
    text's. *)
Lemma vp_from_re : forall (CP : Z) (Σ Σc : rts RT) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (g0 g : G)
    (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z) (Fm VA : Z)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g0)) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ -> (length (rt_frames RT Σ) + fk_of FGzvprintf <= FRAMES_MAX)%nat ->
  CP <= rt_credit RT Σ ->
  gz_room (Some g0) GzPrintf.SN_TEXT_MAX ->
  IcptSnB.fmt_inA bsegs m Fm VA fmt -> GzPrintf.vargs bsegs m (bv_unsigned sp) VA slots args ->
  IcptSnB.vsn_placeA Fm VA fmt slots args ->
  (IcptSnB.fmt_atA bsegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k) ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n)
    ((Fm, zlen fmt + 1) :: IcptSnB.str_bufs slots args) ->
  gvsnprintf gops fmt args = Some out -> IcptSnB.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  VPI 0 Σ Σc c s st m mm lo sp tp g0 g ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
  rt_credit RT Σ - CP + (2 * cr_alloc C PHI0 (cr_of FGz_init) g + gz_Phi C KC phi g + KC + (C + KC) * zlen out)
    <= rt_credit RT Σc ->
  Z.of_nat (length (rt_live RT Σc)) + Z.of_nat (lv_of FGz_init) <= LIVE_MAX ->
  (length (rt_live RT Σc) + lv_of FGz_init <= length (rt_live RT Σ) + lv_of FGzvprintf)%nat ->
  frm0 fc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR rr (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 (wz ((addr (g_self g0) + 120) ≫ 3 + SHB))
                 (wz (addr (g_self g0))) a0 a1 a2 a3 a4 a5 a6 a7 (wz VA) (wz Fm) x4 x5 x6 x7
                 (wz (addr (g_self g0) + 120)) (wz SHB) x10 x11 t3 t4 t5 t6)
            F (wz VP_RE) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (vp_rest g fmt args) st
    (vp_Q CP Σ c s m lo (Some g0) (addr (g_self g0)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP Σ Σc c s st m mm lo g0 g fmt args slots out Fm VA PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
         s11 rr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 x7 x10 x11 t3 t4 t5 t6 F fc
         Hfdo Hms Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW CR LVMi LVi
         Hfc HA.
  pose proof HW as ((Henv1 & Htp & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hgzf1 & ART1 & MI1 & STK1 & _
                    & FRS1 & SP1 & VS1 & LK1 & Hapi1 & Emd1 & Hmw0 & Efd1 & Hu1 & Hx1 & Hwr1 & Hszk1 & Hec1).
  pose proof Henv as (Henv0 & _).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo128 : lo + 128 <= bv_unsigned sp) by (clear - Hlo Hstk_rt; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -128) mod 16 = 0).
  { replace (bv_unsigned sp + -128) with (bv_unsigned sp + (-8) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  assert (LOWc : rt_sp0 RT Σc - STACK_WIN <= lo) by (rewrite SP1; exact Hsp0).
  assert (Hmw : g_mode g = GZ_WRITE) by (rewrite Emd1; exact Hmw0).
  destruct (Hapi1 g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroomg & Hsin & Hmsg & Hout & Hflat & Hszw).
  pose proof Hgzf1 as Hgc. destruct Hgc as [[Hfile Hrel] Hok]. cbn in Hfile.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  assert (OLn : 0 <= (C + KC) * zlen out) by (apply Z.mul_nonneg_nonneg; [clear - HC HKC; lia| unfold zlen; lia]).
  assert (HCP0 : 0 <= C * PHI0) by (apply Z.mul_nonneg_nonneg; [exact HC| exact HPHI0]).
  destruct Hfks as (Hfke & Hfki & Hfkz).
  remember (addr (g_self g0)) as A eqn:EA.
  assert (INA : In (A, 248) (rt_live RT Σc)).
  { rewrite Forall_forall in Hlive1. pose proof (Hlive1 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
    rewrite <- Hfile in Xl. exact Xl. }
  pose proof (af_live_range RT AF Σc mm _ _ ART1 INA) as (HAp0 & HAe & _).
  pose proof (af_sp0_range RT AF Σc mm ART1) as SP0Rc.
  pose proof (Halign _ _ _ _ _ _ _ Henv1) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  rewrite <- Hfile in HA8.
  assert (HAh : A + 248 < 2 ^ 47) by (clear - HAe SP0Rc; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _).
  unfold vp_rest.
  destruct (Z.eqb_spec (g_size g) 0) as [Hs0|Hsn].
  - (* nothing allocated: gz_init(state) *)
    pose proof Hhead as Hh0. unfold head_cells in Hh0. rewrite Hs0 in Hh0.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w2i RT AF A) with (seek := g_seek g);
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hh0 | exact MI1]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (b1 & ->) & HA2). clear HA2x.
    destruct (proj1 Hfresh Hs0) as (Hain0 & Hz0).
    assert (Hout0 : g_direct g <> 0 -> b_ptr (g_out g) = None) by (intros Hd; exact (proj1 (proj2 Hfresh Hd))).
    pose proof (HINIT g A Hs0 Hmw Hain0 Hz0 Hout0 Hmsg) as HI. unfold gz_contract_A, call_contract_A in HI.
    rewrite Hpci in HI.
    pose proof CR as CR0. unfold cr_alloc in CR0. rewrite (proj2 (Z.eqb_eq (g_size g) 0) Hs0) in CR0.
    pose proof (gz_Phi_nonneg C KC phi HC HKC Hphi g ltac:(clear - Hain; lia) ltac:(clear - Hskip; lia)) as HPg.
    rewrite gbind_mbind.
    eapply implMA_bind. all: first [exact obsF_sym' | exact obsF_trans' | exact Hnobs | idtac].
    { eapply vp_implMA_path. eapply HI. 15: exact HA2.
      - exact (conj Henv1 (conj Htp (conj Hlive1 (conj Hcl1 (conj Hcf1 Hbd1))))).
      - split; [exact Hgzf1| reflexivity].
      - constructor.
      - rewrite Esp. clear - Hlo Hstk_i. lia.
      - rewrite Esp. exact E16.
      - exact Hfc.
      - exact (pin_fdfs_only PMc mo0 Hfdo).
      - exact (pin_mat_stable PMc mo0 Hms).
      - exact ART1.
      - split; [rewrite Esp; exact STK1|]. split; [exact LOWc|].
        split; [rewrite Esp; unfold RT_STACK; clear - Hlo Hstk_rt; lia|]. split; [rewrite Esp; clear - Htop; lia|].
        rewrite Esp. exact E16.
      - rewrite Esp, (rt_ceil_vsh RT Σ Σc VS1). clear - Hceil. lia.
      - rewrite FRS1. clear - Hfk Hfki. lia.
      - clear - CR0 Hcr OLn HKC HPg HCP0 Hcri. lia.
      - exact LVMi. }
    intros [gi r0] st2 cf2 ((mop & trp & mo1p & Hrun) & (Σ2 & HAs2 & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2)).
    pose proof (vp_init_want g st mop trp gi r0 st2 mo1p Hrun) as Hsw0.
    destruct (asta_eq RT Σ2 _ _ cf2 HAs2) as (ms3 & (Hpost & Haft) & HC3).
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                       -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
    destruct Haft as (ART2 & MI2 & STK2). rewrite Esp in STK2. cbn [ms_mem] in ART2, MI2, STK2.
    destruct HR2 as (((Ea0 & Hgzf2) & Hfresh2 & Hmsg2 & Hout2) & Hrc & Efd2 & Emd2 & Eai2 & Epos2 & Eseek2 & Eskip2
                     & Esrc2 & Edir2 & Ephi2).
    cbn [fst snd] in Ea0, Hgzf2, Hfresh2, Hmsg2, Hout2, Hrc, Efd2, Emd2, Eai2, Epos2, Eseek2, Eskip2, Esrc2, Edir2,
                     Ephi2, Henv2, Hlive2, Hbd2, LK2.
    rewrite gzw_wz in Ea0. subst e0.
    replace (ret_pc (wz VP_RI)) with (wz VP_RI) in HC3 by (symmetry; apply ret_pc_even; unfold VP_RI; lia).
    cbv beta iota.
    assert (Hmw2 : g_mode gi = GZ_WRITE) by (rewrite Emd2; exact Hmw).
    assert (Hai2 : s_ain (g_strm gi) = 0) by (rewrite Eai2; exact Hain0).
    assert (Eu2 : gz_used gi = gz_used g) by (unfold gz_used; rewrite Epos2, Eseek2, Eskip2; reflexivity).
    assert (Ephg : gz_phi phi g = 0) by (unfold gz_phi; rewrite Hz0; reflexivity).
    assert (Epot : gz_Phi C KC phi gi = gz_Phi C KC phi g + C * gz_phi phi gi).
    { unfold gz_Phi, gz_pot, gz_pend, gz_skp, gz_ind. rewrite Eai2, Eseek2, Eskip2, Ephg. ring. }
    pose proof (Z.mul_le_mono_nonneg_l _ _ C HC Ephi2) as HCphi.
    assert (Hszw2 : size_want gi).
    { destruct Hrc as [[Er _]|[_ Es]]; [exact (Hsw0 Er)| left; rewrite Es; exact Hs0]. }
    assert (Hapi2 : api_ok (Some gi)).
    { apply api_of_wA; [exact Hmw2| exact Hfresh2| exact Hmsg2| exact Hout2
                       | intros Ha; exfalso; exact (Ha Hai2)| intros _ Ha; exfalso; exact (Ha Hai2)
                       | intros Ha; exfalso; exact (Ha Hai2)
                       | destruct Hsin as [off Eoff]; exists off; rewrite Esrc2; exact Eoff| exact Hszw2]. }
    assert (HW2 : VPI 0 Σ Σ2 c s st2 m m2 lo sp tp g0 gi ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
    { subst A.
      apply (vp_callback (api_ok (Some g)) 0 0 [] Σ Σc Σ2 c s st st2 m mm m2 lo sp tp g0 g gi ra s0 s1 s2 s3 s4 s5
               s6 s7 s8 s9 s10 s11 HW Hlo128 Hsp63 HTPl (fun _ _ => I) (fun _ _ => I) Henv2 Hlive2 Hcl2 Hcf2 Hbd2 Hfr2
               ART2 MI2 STK2 FRS2 SP2 VS2 LK2 Hgzf2 Hapi2 Emd2 Efd2).
      - rewrite Eu2. exact Hu1.
      - rewrite Epos2. exact Hx1.
      - apply sz_keep_of; [exact Emd2| intros Hn; exfalso; exact (Hn Hs0)| | rewrite Epos2; apply Z.le_refl].
        intros _. destruct Hrc as [[_ H8]|[_ Es]]; [right; exact H8| left; rewrite Es; exact Hs0].
      - exact (vp_errno_frame _ _ _ _ _ _ Hfr2 Hec1). }
    assert (CRi : rt_credit RT Σ - CP + (gz_Phi C KC phi gi + KC + (C + KC) * zlen out) <= rt_credit RT Σ2).
    { rewrite Epot. clear - CR0 CR2 HCphi HCP0 Hcri. lia. }
    destruct Hrc as [[Er0 Hsz8] | [Er0 Hszf]]; subst r0.
    + (* 0: the buffers set, on at the skip test *)
      change (0 =? -1) with false. cbv iota.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
                (asta_pin RT Σ2 _ _ cf2 HC3)).
      { intros ms <-. eapply (vp_w3s A); first [exact MI2 | exact HAp0 | exact HA8 | exact HAh]. }
      intros c4 HA4x. destruct (ASTA_unpack RT Σ2 _ _ c4 HA4x) as (ms4 & (b1' & ->) & HA4). clear HA4x.
      subst A.
      exact (vp_from_s CP Σ Σ2 c s st2 m m2 lo g0 gi fmt args slots out Fm VA (fun _ => True) (cfg_model cf2) c4 ra sp gp
               tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz VP_RI) v0 v1 v2 (wz 0) b1' e2 e3 e4 e5 e6 e7 x4 x6 x7 x11
               v3 v4 v5 v6 FF2 fc2 fdfs_only_true mat_stable_true Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva
               Hpl Hlit HBs Hgv Hsh Hol HW2 ltac:(clear - Hsz8; lia) CRi ltac:(clear - LVMi LV2; lia)
               ltac:(clear - LVi LV2; lia) Hfc2 HA4).
    + (* -1: the handle's err, back to the caller *)
      change (-1 =? -1) with true. cbv iota. rewrite gret_mret.
      pose proof Hgzf2 as Hg2c. destruct Hg2c as [[Hfile2 Hrel2] Hok2]. cbn in Hfile2.
      destruct (Hok2 gi eq_refl) as [Hgok2 _].
      assert (Herr2 : - 2 ^ 31 <= g_err gi < 2 ^ 31).
      { pose proof Hgok2 as Hgo2. unfold gz_ok in Hgo2. unfold in_int in Hgo2. tauto. }
      destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2
                         & pad02 & pad12 & p12 & p22 & Hhead2 & _).
      assert (INA2 : In (A, 248) (rt_live RT Σ2)).
      { rewrite Forall_forall in Hlive2. pose proof (Hlive2 _ (or_introl eq_refl)) as Xl. cbn [fst snd] in Xl.
        rewrite <- Hfile2 in Xl. exact Xl. }
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
                (asta_pin RT Σ2 _ _ cf2 HC3)).
      { intros ms <-. eapply (vp_w3f RT AF A) with (seek := g_seek gi) (pcr := VP_RI);
          first [exact HAp0 | exact HA8 | exact HAh | exact ART2 | exact INA2 | exact Hhead2 | exact MI2 | exact Herr2
                | (left; reflexivity)]. }
      intros c4 HA4x. destruct (ASTA_unpack RT Σ2 _ _ c4 HA4x) as (ms4 & (b1' & ->) & HA4). clear HA4x.
      subst A.
      eapply (vp_finish CP 0 (g_err gi) Σ Σ2 c s st2 m m2 lo g0 gi (fun _ => True) (cfg_model cf2) c4);
        [exact mat_stable_true| exact Henv0| exact HW2| (unfold GzPrintf.SN_TEXT_MAX; lia)| (clear - Herr2; lia)
        | | (clear - LVi LV2; lia)| exact Hfc2| exact Hlo128| exact Hsp63| exact HA4].
      rewrite (cr_backo_write C KC phi gi Hmw2). unfold cr_back. clear - CRi OLn HKC. lia.
  - (* the buffers exist *)
    rewrite gbind_mbind, gret_mret. apply (implMA_mret_bind nstep obsF). cbv beta iota.
    change (0 =? -1) with false. cbv iota.
    assert (CRs : rt_credit RT Σ - CP + (gz_Phi C KC phi g + KC + (C + KC) * zlen out) <= rt_credit RT Σc).
    { unfold cr_alloc in CR. rewrite (proj2 (Z.eqb_neq (g_size g) 0) Hsn) in CR. clear - CR. lia. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf Hms HA).
    { intros ms <-. eapply (vp_w2s RT AF A) with (seek := g_seek g);
        first [exact HAp0 | exact HA8 | exact HAh | exact ART1 | exact INA | exact Hhead | exact MI1
              | (clear - Hsize Hsn; lia)]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σc _ _ c2 HA2x) as (ms2 & (b0 & b1 & ->) & HA2). clear HA2x.
    subst A.
    exact (vp_from_s CP Σ Σc c s st m mm lo g0 g fmt args slots out Fm VA PMc mo0 c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 rr t0 t1 t2 b0 b1 a2 a3 a4 a5 a6 a7 x4 x6 x7 x11 t3 t4 t5 t6 F fc Hfdo Hms Henv HART Hcall Hlo
             Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl Hlit HBs Hgv Hsh Hol HW Hsn CRs ltac:(clear - LVMi; lia)
             ltac:(clear - LVi; lia) Hfc HA2).
Qed.

(** The Z_STREAM_ERROR returns (NULL, or a handle not writing): from the epilogue with -2 in a0 after the
    prologue's stores, at the entry's runtime, state and handle: the contract's post. *)
Lemma vp_serr : forall (CP : Z) (f : option G) (file : Z) (Σ : rts RT) (c : Cl) (s : St) (m m1 : mem) (lo : Z)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (j0 j1 j2 : list byte),
  mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 128 <= bv_unsigned sp ->
  gzf s m file f -> api_ok f -> errno_cellA m -> cr_backo C KC phi f <= CP ->
  munch [(bv_unsigned sp - 128, bv_unsigned sp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  frm0 fc ->
  ASTA RT Σ (pin PMc mo0)
    (eq (MS (mkR r0 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 x0 x1 (wz (-2)) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6
                 x7 x8 x9 x10 x11 t3 t4 t5 t6)
            F (wz VP_EP) fc None m1 (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (mret (f, Z_STREAM_ERROR)) s
    (vp_Q CP Σ c s m lo f file ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf.
Proof.
  intros CP f file Σ c s m m1 lo PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc j0 j1 j2
         Hms Henv HART Hcall Hlo128 Hf Hapi Hec Hcp MU1 WM1 MI1 FR1 Hfc HA.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo HART Hsp0 MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned f)) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU1 WM1). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned f)) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 (owned f) sp (wz (bv_unsigned sp + -128)) tp lo Henv0 ltac:(rewrite Esp; lia) MUo
                WM1 MI1) as Henv1.
  destruct (Lown c s m m1 (owned f) sp tp lo Henv0 MUo WM1 MI1) as [_ Hfr0].
  pose proof (Lstk _ _ _ _ _ _ _ Henv1) as STK1. rewrite Esp in STK1.
  assert (Hec1 : errno_cellA m1).
  { apply (errno_munch m m1 _ Hec MU1 WM1). cbn [disjoint_from]. split; [| exact I]. unfold TP_A in *. lia. }
  assert (Hf1 : match f with Some _ => gzf s m1 file f | None => True end).
  { destruct f as [g|]; [| exact I].
    pose proof Hf as [[Hfile _] _]. cbn in Hfile. subst file.
    exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Hf
             (proj1 (Hapi g eq_refl)) Hk0). }
  apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _
           (vp_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (f, Z_STREAM_ERROR) s) cf Hms HA).
  - intros ms <-.
    apply (vp_exit f file (f, Z_STREAM_ERROR) Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s m m1 lo
             r0 t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc j0 j1 j2
             Henv0 Henv1 Htp Hlive Hcl Hcf Hbd (Lmono c s s m m1 sp sp [] ERRNO_IV Hfr0 (Z.le_refl _) (fun _ _ => I))
             FR1 ART1 MI1 STK1); [| exact (sz_keep_refl f)| exact Hec1| exact Hfc| exact Hlo128| exact Hsp63].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf1]|]. cbn [fst snd].
    split; [unfold Z_STREAM_ERROR; lia|]. split; [apply gz_step_same; unfold GzPrintf.SN_TEXT_MAX; lia| exact Hapi].
  - intros c' Hun. destruct (asta_unpin RT Σ PMc mo0 _ c' Hun) as [HA' _].
    exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')|]. split; [reflexivity|].
    split; [cbn [fst]; clear - Hcp; lia|]. split; [reflexivity|]. split; [reflexivity|].
    split; [lia| exact (live_keep_refl _ _ _)].
Qed.

Hypothesis Hpc : pc_of FGzvprintf = VP.

(** GzWrite's gzvprintf on a live handle, as its entry test, gz_error and [vp_rest]. *)
Lemma vp_model : forall (g : G) (fmt : list Z) (args : list gz_arg),
  gzvprintf gops gfuel (Some g) fmt args
  = (if not_writing g then gret gops (Some g, Z_STREAM_ERROR)
     else gbind gops (gz_error gops g Z_OK None) (fun g' => vp_rest g' fmt args)).
Proof. intros g fmt args. reflexivity. Qed.

(** gzvprintf's contract on the ASan image at zlib 1.4, in the refund form. *)
Theorem gzvprintf_okA : gzvprintf_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                          iblocks env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof.
  unfold gzvprintf_stmtAr, call_contract_Ar. intros f file Fm VA fmt args slots out Hgv Hsh Hol Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hfmt & Ha1 & Ha2 & Hva & Hpl & Hlit & Hwok & Hec) HBs Hlo Hsp Hfc Hfdo Hms
         HART Hcall Hceil Hfk Hcr Hlvr HA.
  subst a1 a2. pose proof Hat as [Hf Ha0]. subst a0.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW.
  assert (HTPl : TP_A < lo) by (unfold TP_A, SEGTOP_A, STACK_WIN in *; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo128 : lo + 128 <= bv_unsigned sp) by (clear - Hlo Hstk_rt; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (E16 : (bv_unsigned sp + -128) mod 16 = 0).
  { replace (bv_unsigned sp + -128) with (bv_unsigned sp + (-8) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hlo7 : 0x7fff7f800000 <= lo) by (clear - Hsp0 SPW; unfold STACK_WIN in *; lia).
  assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (OLn : 0 <= (C + KC) * zlen out) by (apply Z.mul_nonneg_nonneg; [clear - HC HKC; lia| unfold zlen; lia]).
  destruct Hfks as (Hfke & Hfki & Hfkz).
  remember (cr_flusho C KC phi PHI0 (cr_of FGz_init) f + (C + KC) * zlen out + 2 * cr_of FGz_error) as CP eqn:ECP.
  change (implMA bsegs node nstep obsF (gzvprintf gops gfuel f fmt args) s
            (vp_Q CP Σ c s m lo f file ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf).
  assert (Hcpb : cr_backo C KC phi f <= CP).
  { pose proof (cr_backo_le_flush C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) f Hcri) as Hb. rewrite ECP.
    clear - Hb OLn Hcre. lia. }
  (* the Z_STREAM_ERROR returns *)
  assert (Hexit : (forall g, f = Some g -> not_writing g = true) ->
                  implMA bsegs node nstep obsF (gret gops (f, Z_STREAM_ERROR)) s
                    (vp_Q CP Σ c s m lo f file ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf).
  { intros Hx. rewrite gret_mret. destruct f as [g|].
    - (* a handle not writing *)
      pose proof Hf as [[Hfile Hrel] Hok]. cbn in Hfile. subst file.
      destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. pose proof Hgok as Hgo. gz_ok_parts Hgo.
      assert (INA : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
      pose proof (af_live_range RT AF Σ m _ _ HART INA) as (HAp0 & HAe & _).
      pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
      assert (HAlo : addr (g_self g) + 248 <= lo) by (clear - HAe Hsp0; lia).
      assert (HAh : addr (g_self g) + 248 < 2 ^ 47) by (clear - HAe SP0R; unfold USTACK_TOP, STACK_WIN in *; lia).
      destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0
                        & pad1 & p1 & p2 & Hhead & _).
      destruct (vp_pads g m _ nxt inp outp start skip how eof past rst pad0 pad1 Hhead) as (LP0 & LP1 & HAG).
      pose proof (Hx g eq_refl) as Hnw.
      assert (HN : g_mode g <> GZ_WRITE \/ (g_err g <> 0 /\ g_again g = 0)).
      { unfold not_writing in Hnw. apply orb_true_iff in Hnw as [Hq1|Hq2].
        - left. apply negb_true_iff, Z.eqb_neq in Hq1. exact Hq1.
        - right. apply andb_true_iff in Hq2 as [Hq2 Hq3]. apply negb_true_iff, Z.eqb_neq in Hq2.
          apply Z.eqb_eq in Hq3. exact (conj Hq2 Hq3). }
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _ _ cf Hms HAp).
      { intros ms <-. eapply (evt_eq bsegs);
          [| eapply (vp_w0x RT AF (addr (g_self g))) with (seek := g_seek g) (usp := bv_unsigned sp) (lo := lo);
               first [exact HAp0 | exact HA8 | exact HAh | exact HART | exact Hsp0 | exact INA | exact Hst | exact Htop
                     | exact Hlo7 | exact HAlo | exact (af_client_consts RT AF Σ m HART) | exact Hhead | exact LP0
                     | exact LP1 | exact HAG | exact HN | exact MI | (clear - Hlo128; lia)
                     | (clear - Hmode; unfold in_int in Hmode; lia) | (clear - Herr; unfold in_int in Herr; lia)
                     | (clear - Hagain; unfold in_int in Hagain; lia)]].
        rewrite <- ESP. reflexivity. }
      intros c2 HA2x.
      destruct (ASTA_unpack RT Σ _ _ c2 HA2x)
        as (ms2 & (m1 & j0 & j1 & j2 & r0 & u0 & u1 & u2 & x0 & x1 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x2 & x3 & x4
                   & x5 & x6 & x7 & x8 & x9 & x10 & x11 & u3 & u4 & u5 & u6 & -> & FR1 & ST1 & MU1 & WM1 & MI1) & HA2).
      clear HA2x.
      exact (vp_serr CP (Some g) (addr (g_self g)) Σ c s m m1 lo PMc (cfg_model cf) c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 r0 u0 u1 u2 x0 x1 b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 u3 u4 u5 u6 F fc
               j0 j1 j2 Hms Henv HART Hcall Hlo128 Hf Hapi Hec Hcpb MU1 WM1 MI1 FR1 Hfc HA2).
    - (* NULL *)
      pose proof Hf as [Hfile _]. cbn in Hfile. subst file.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _ _ cf Hms HAp).
      { intros ms <-. eapply (evt_eq bsegs);
          [| eapply (vp_w0null RT AF) with (usp := bv_unsigned sp) (lo := lo);
               first [exact HART | exact Hsp0 | exact Hst | exact Htop | exact Hlo7 | exact MI
                     | (clear - Hlo128; lia)]].
        rewrite <- ESP. reflexivity. }
      intros c2 HA2x.
      destruct (ASTA_unpack RT Σ _ _ c2 HA2x)
        as (ms2 & (m1 & j0 & j1 & j2 & r0 & u0 & u1 & u2 & x0 & x1 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x2 & x3 & x4
                   & x5 & x6 & x7 & x8 & x9 & x10 & x11 & u3 & u4 & u5 & u6 & -> & FR1 & ST1 & MU1 & WM1 & MI1) & HA2).
      clear HA2x.
      exact (vp_serr CP None 0 Σ c s m m1 lo PMc (cfg_model cf) c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 r0 u0 u1 u2 x0 x1 b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 u3 u4 u5 u6 F fc
               j0 j1 j2 Hms Henv HART Hcall Hlo128 Hf Hapi Hec Hcpb MU1 WM1 MI1 FR1 Hfc HA2). }
  destruct f as [g|]; [| apply Hexit; intros g E; discriminate E].
  rewrite vp_model.
  destruct (not_writing g) eqn:Hnw; [apply Hexit; intros g' E; inversion E; subst g'; exact Hnw|].
  clear Hexit.
  assert (Hmw : g_mode g = GZ_WRITE).
  { unfold not_writing in Hnw. apply orb_false_iff in Hnw as [Hq1 _]. apply negb_false_iff in Hq1.
    apply Z.eqb_eq in Hq1. exact Hq1. }
  assert (Hstall : g_err g = 0 \/ g_again g <> 0).
  { unfold not_writing in Hnw. apply orb_false_iff in Hnw as [_ Hq2]. apply andb_false_iff in Hq2 as [Hq2|Hq2].
    - left. apply negb_false_iff in Hq2. apply Z.eqb_eq in Hq2. exact Hq2.
    - right. apply Z.eqb_neq in Hq2. exact Hq2. }
  pose proof Hf as [[Hfile Hrel] Hok]. cbn in Hfile. subst file.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroomg & Hsin & Hmsg & Hout & Hflat & Hszw).
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_live_range RT AF Σ m _ _ HART INA) as (HAp0 & HAe & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|iv0 l0 HA8 _]. cbn [fst] in HA8.
  assert (HAlo : addr (g_self g) + 248 <= lo) by (clear - HAe Hsp0; lia).
  assert (HAh : addr (g_self g) + 248 < 2 ^ 47) by (clear - HAe SP0R; unfold USTACK_TOP, STACK_WIN in *; lia).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0
                    & pad1 & p1 & p2 & Hhead & _).
  destruct (vp_pads g m _ nxt inp outp start skip how eof past rst pad0 pad1 Hhead) as (LP0 & LP1 & HAG).
  assert (Hhead0 : rw_cells bsegs m (addr (g_self g))
            (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) GZ_WRITE (g_fd g) (addr (fst (g_path g))) (g_size g)
               (g_want g) inp outp (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip
               (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1)) by (rewrite <- Hmw; exact Hhead).
  (* the walk to gz_error's entry *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _ _ cf Hms HAp).
  { intros ms <-. eapply (evt_eq bsegs);
      [| eapply (vp_w0e RT AF (addr (g_self g))) with (seek := g_seek g) (usp := bv_unsigned sp) (lo := lo);
           first [exact HAp0 | exact HA8 | exact HAh | exact HART | exact Hsp0 | exact INA | exact Hst | exact Htop
                 | exact Hlo7 | exact HAlo | exact (af_client_consts RT AF Σ m HART) | exact Hhead0 | exact LP0
                 | exact LP1 | exact HAG | exact Hstall | exact MI | (clear - Hlo128; lia)
                 | (clear - Herr; unfold in_int in Herr; lia) | (clear - Hagain; unfold in_int in Hagain; lia)]].
    rewrite <- ESP. reflexivity. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ _ _ c2 HA2x)
    as (ms2 & (m1 & j0 & j1 & j2 & u0 & u1 & u2 & u3 & u4 & u5 & u6 & -> & FR1 & ST1 & MU1 & WM1 & MI1) & HA2).
  clear HA2x.
  pose proof (vp_enter Σ c s m m1 lo sp tp g ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j1 j2 Henv HART Hcall Hlo128
                Hf Hapi Hmw (Hwok g eq_refl Hmw) Hec MU1 WM1 MI1 FR1) as HW1.
  pose proof HW1 as ((Henv1 & _ & _ & _ & _ & _) & Hfr1 & Hgzf1 & ART1 & _ & STK1 & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & _ & Hec1).
  pose proof Hgzf1 as [[_ Hrel1] _].
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfld1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof Hmem1 as (_ & _ & _ & Hmpath1 & _).
  (* gz_error's premises (PGzflushB's): the blocks it keeps, apart from the state block; at most 9 *)
  assert (Hwin : forall iv, In iv (fp_of addr (wrest dblocks iblocks g)) ->
                            In iv (fp_of addr (gz_owned dblocks iblocks g))).
  { intros iv Hiv. unfold wrest, gz_owned, fp_of in Hiv |- *. rewrite !map_app in Hiv. rewrite !map_app.
    cbn [map] in Hiv |- *. rewrite map_app.
    apply in_app_or in Hiv. apply in_or_app. destruct Hiv as [Hiv|Hiv]; [left; exact Hiv|]. right.
    destruct Hiv as [Hiv|Hiv]; [left; exact Hiv|]. right. apply in_or_app. right. exact Hiv. }
  assert (Hsep : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                   (fp_of addr (wrest dblocks iblocks g))).
  { apply Forall_forall. intros iv Hiv. pose proof Hdisj1 as Hd0. unfold gz_fp, gz_allocs in Hd0.
    cbn [fp_of map ivs_disjoint] in Hd0.
    destruct Hd0 as [Hd _]. rewrite Forall_forall in Hd. exact (Hd iv (Hwin iv Hiv)). }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em. pose proof Hrng1 as Hrng0. rewrite Forall_forall in Hrng0.
    assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
    { unfold gz_fp, gz_allocs, gz_owned, fp_of. rewrite Em. cbn [map]. right. rewrite map_app. apply in_or_app.
      right. cbn [map app]. right. left. reflexivity. }
    pose proof (Hrng0 _ Hin) as Hr. cbn [fst snd] in Hr. assert (0 <= zlen bs) by (unfold zlen; lia). lia. }
  assert (Hlen9 : (length (wrest dblocks iblocks g) <= 9)%nat).
  { unfold wrest, z_allocs. rewrite length_app. cbn [length].
    assert (Hb : Nat.le (length (if g_size g =? 0 then (@nil (ptr * Z))
                                 else buf_allocs (g_in g) ++ buf_allocs (g_out g))) 2%nat).
    { destruct (g_size g =? 0); [cbn; lia|]. rewrite length_app. unfold buf_allocs.
      destruct (b_ptr (g_in g)), (b_ptr (g_out g)); cbn; lia. }
    destruct (s_z (g_strm g)) as [|d|i]; [cbn| pose proof (Hdblen d)| pose proof (Hiblen i)]; lia. }
  pose proof (HERR g Z_OK None 0 (wrest dblocks iblocks g) nxt1 inp1 outp1 start1 skip1 how1 eof1 past1 rst1 pad01 pad11
                ltac:(unfold in_int, Z_OK; lia) Herr Hnz Hhi
                Hplen ltac:(unfold wrest; apply in_or_app; right; left; reflexivity) Hlen9 Hsep Hmsg Hmr) as HE.
  cbv zeta in HE. rewrite Hpce in HE.
  pose proof (cr_flusho_nonneg C KC phi PHI0 HC HKC Hphi HPHI0 (cr_of FGz_init) g Hcri ltac:(clear - Hain; lia)
                ltac:(clear - Hskip; lia)) as HCF0.
  rewrite gbind_mbind.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HA2.
  { exact HE. }
  { split; [exact (Lperm _ _ _ _ _ _ _ _ (wrest_perm _ _ g) Henv1)|]. split; [exact Htp|].
    split; [exact (Permutation_Forall (wrest_perm _ _ g) Hlive)|]. split; [exact Hcl|]. split; [exact Hcf|].
    rewrite <- (Permutation_length (wrest_perm _ _ g)). exact Hbd. }
  { split; [exact Hhead1|]. split; [split; [exact (proj1 Hmpath1)| exact Hpath]|]. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity| reflexivity]. }
  { constructor. }
  { rewrite Esp. clear - Hlo Hstk_e. lia. }
  { rewrite Esp. exact E16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc (cfg_model cf) Hfdo). }
  { exact (pin_mat_stable PMc (cfg_model cf) Hms). }
  { exact ART1. }
  { split; [rewrite Esp; exact STK1|]. split; [exact Hsp0|].
    split; [rewrite Esp; unfold RT_STACK; clear - Hlo Hstk_rt; lia|]. split; [rewrite Esp; clear - Htop; lia|].
    rewrite Esp. exact E16. }
  { rewrite Esp. clear - Hceil. lia. }
  { clear - Hfk Hfke. lia. }
  { rewrite ECP in Hcr. clear - Hcr HCF0 OLn Hcre. lia. }
  { clear - Hlvr Hlvs. lia. }
  intros g' st1 cf1 (Σ2 & HAs2 & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
  destruct (asta_eq RT Σ2 _ _ cf1 HAs2) as (ms3 & (Hpost & Haft) & HC2').
  destruct Hpost as (v0 & v1 & v2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
  destruct Haft as (ART2 & MI2 & STK2). rewrite Esp in STK2. cbn [ms_mem] in ART2, MI2, STK2.
  destruct HR2 as (Her & Hmok' & Hnone & Hhead' & _).
  pose proof (Hnone eq_refl) as Hnm.
  replace (ret_pc (wz VP_RE)) with (wz VP_RE) in HC2' by (symmetry; apply ret_pc_even; unfold VP_RE; lia).
  (* the handle after gz_error: related at the new memory, in range, the API invariant kept *)
  pose proof (rel_err_gw addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m1 m2 g g' Z_OK
                nxt1 inp1 outp1 start1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1 pad01 pad11 p11 p21
                Hmw Hsrc Hzs1 Hfld1 Hmem1 Hz1 Hdisj1 Hrng1 Hkp2 Her Hnm Hhead') as Hrel2.
  pose proof (vp_gz_ok_err g g' Z_OK Hgok Her ltac:(unfold in_int, Z_OK; lia)) as Hgok'.
  pose proof (api_err_w g g' Z_OK Hapi Hmw Hmok' Her) as Hapi'.
  destruct Her as (h' & e' & mg' & Eg' & He' & Hh'). subst g'. cbn in Hnm. subst mg'.
  set (g' := set_msg None (set_err e' (set_have h' g))) in *.
  assert (HPg : Permutation ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ wrest dblocks iblocks g) (owned (Some g'))).
  { change (g_self g') with (g_self g) at 1. apply (wrest_perm' _ _ g g'); reflexivity. }
  pose proof (live_keep_perm_r _ _ _ _ _ _ HPg (live_keep_perm_l _ _ _ _ _ _ (wrest_perm _ _ g) LK2)) as LK2'.
  assert (Hgzf2 : gzf st1 m2 (addr (g_self g)) (Some g')).
  { split; [split; [reflexivity| exact Hrel2]|].
    intros gq Eq. inversion Eq; subst gq. split; [exact Hgok'| split; [exact Hnz| exact Hhi]]. }
  assert (HW2 : VPI 0 Σ Σ2 c s st1 m m2 lo sp tp g g' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  { apply (vp_callback (api_ok (Some g)) 0 0 [] Σ Σ Σ2 c s s st1 m m1 m2 lo sp tp g g g' ra s0 s1 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 HW1 Hlo128 Hsp63 HTPl (fun _ _ => I) (fun _ _ => I) (Lperm _ _ _ _ _ _ _ _ HPg Henv2)
             (Permutation_Forall HPg Hlive2) Hcl2 Hcf2).
    - rewrite <- (Permutation_length HPg). exact Hbd2.
    - exact Hfr2.
    - exact ART2.
    - exact MI2.
    - exact STK2.
    - exact FRS2.
    - exact SP2.
    - exact VS2.
    - exact LK2'.
    - exact Hgzf2.
    - exact Hapi'.
    - reflexivity.
    - reflexivity.
    - unfold g', gz_used. cbn. lia.
    - apply Z.le_refl.
    - intros Hq0 gq Eq Hm. inversion Eq; subst gq. exact (Hq0 g eq_refl Hm).
    - exact (vp_errno_frame _ _ _ _ _ _ Hfr2 Hec1). }
  assert (CRre : rt_credit RT Σ - CP + (2 * cr_alloc C PHI0 (cr_of FGz_init) g' + gz_Phi C KC phi g' + KC
                                        + (C + KC) * zlen out) <= rt_credit RT Σ2).
  { change (cr_alloc C PHI0 (cr_of FGz_init) g') with (cr_alloc C PHI0 (cr_of FGz_init) g).
    change (gz_Phi C KC phi g') with (gz_Phi C KC phi g).
    rewrite ECP, (cr_flusho_write C KC phi PHI0 (cr_of FGz_init) g Hmw). unfold cr_flusha. clear - CR2 Hcre. lia. }
  exact (vp_from_re CP Σ Σ2 c s st1 m m2 lo g g' fmt args slots out Fm VA (fun _ => True) (cfg_model cf1) cf1 ra sp gp
           tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz VP_RE) v0 v1 v2 b0 b1 b2 b3 b4 b5 b6 b7 s4 s5 s6 s7 s10 s11
           v3 v4 v5 v6 FF2 fc2 fdfs_only_true mat_stable_true Henv HART Hcall Hlo Hsp Hceil Hfk Hcr Hroom Hfmt Hva Hpl
           Hlit HBs Hgv Hsh Hol HW2 CRre ltac:(clear - Hlvr LV2 Hlvs; lia) ltac:(clear - LV2 Hlvs; lia) Hfc2
           (asta_pin RT Σ2 _ _ cf1 HC2')).
Qed.

End GzvprintfS.
