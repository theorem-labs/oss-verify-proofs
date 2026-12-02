(*                      (                            , helper of             , scope (2);                   ): PROOF of the AU
   site                                  (         ,         , placed). Tree path                                                   
   Route:          's placed                                    (made from it by                          the same site shape, a
   call on a K_DEF slot's stream from sp = ac_sp F with its free stack [ac_lo F, ac_sp F), then the slot re-filed at hn by REFILE),
   with the call law PRIME : ZdStmt2A.deflatePrime_stmtA (its stack ZdStmt2A.PRIME_STACK_A = 128 + 16, the placed AU statement's)
   and three model facts of zlib 1.4's Api14.deflatePrime14_m proved here (blocks and gz header kept: dprime14_blks /
   dprime14_gzhead, by the fst forms as DU/ZtKeepU's dprime_fst, never from the pair equation; the header keys:
                            , placed). Helpers kept from the tune proof (   , their sources there).
   Section hypotheses: REFILE : A_refileS.refile_defA_stmt; PRIME : ZdStmt2A.deflatePrime_stmtA (            's AU
   Zd/ZdPrimeA5.deflatePrime_stmtA_ok closes it); SREP_DA (iff_refl at the instance). The theorem is at
   LibRepA.librepA srep_defA srep_infA trepA tfpA, hp / AI / glob_shzA free. Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 Api14 Trees.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmt2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import deflatePrime_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** zlib 1.4's deflatePrime keeps the stream's blocks and its gz header (the fst forms first, as DU/ZtKeepU's dprime_fst:
    taking the state out of a pair equation whose left side holds deflatePrime_loop 20 costs the kernel minutes at Qed) *)
Lemma blk_bi_flushP : forall s, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.bi_flush s)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA s.
Proof.
  intros s. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.bi_flush.
  destruct (Z.eqb _ 16); [reflexivity|]. destruct (Z.leb 8 _); reflexivity.
Qed.
Lemma blk_prime_loopP : forall fuel s bits value,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePrime_loop fuel s bits value)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA s.
Proof.
  induction fuel as [|f IH]; intros s bits value; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePrime_loop]; [reflexivity|]. cbv zeta.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_flush_bits.
  match goal with |- context [if ?c then _ else _] => destruct c end; [| rewrite IH]; rewrite blk_bi_flushP; reflexivity.
Qed.
Lemma dprime14_fst_blks : forall s bits value,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m s bits value))
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA s.
Proof.
  intros s bits value. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck s); [reflexivity|].
  destruct (_ || _); [reflexivity|]. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst].
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.pend_to_start. destruct (negb _); reflexivity.
  - rewrite blk_prime_loopP. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.pend_to_start. destruct (negb _); reflexivity.
Qed.
Lemma dprime14_blks : forall s bits value s' rc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m s bits value = (s', rc) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA s.
Proof. intros s bits value s' rc E. pose proof (dprime14_fst_blks s bits value) as G. rewrite E in G. exact G. Qed.
Lemma dprime14_fst_gz : forall s bits value,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m s bits value))
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead s.
Proof.
  intros s bits value. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck s); [reflexivity|].
  destruct (_ || _); [reflexivity|]. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst].
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.pend_to_start. destruct (negb _); reflexivity.
  - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtKeepU.gz_deflatePrime_loop. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.pend_to_start. destruct (negb _); reflexivity.
Qed.
Lemma dprime14_gzhead : forall s bits value s' rc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m s bits value = (s', rc) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead s.
Proof. intros s bits value s' rc E. pose proof (dprime14_fst_gz s bits value) as G. rewrite E in G. exact G. Qed.

(** a payload arena block is an arena block (A_refileA.pay_arena_InA, restated: the proof imports no A_refileA) *)
Lemma pay_arena_InA5 : forall (b : ablk3) LA, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) -> In b LA.
Proof.
  intros b LA H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA in H.
  rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H.
Qed.

(**        's /        's helpers (11-15 A5_tuneA.v:133-169) *)
Lemma disj_ofF5 : forall W A0 n0, Forall (fun iv : Z * Z => A0 + n0 <= fst iv \/ snd iv <= A0) W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W A0 n0.
Proof.
  induction W as [|[l h] W IH]; intros A0 n0 H; cbn [disjoint_from]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [cbn in H1; lia| exact (IH _ _ H2)].
Qed.
Lemma outside_app5 : forall W1 W2 x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W1 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W2 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside (W1 ++ W2) x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H1 H2; cbn [app outside] in *; [exact H2| split; [exact (proj1 H1)| exact (IH _ _ (proj2 H1) H2)]]. Qed.
Lemma blk_ivlsA5 : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA L ids).
Proof.
  intros L ids P. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.

(** a store window above [B] misses every range below it (11-15 A_wdsiteA.v:211) *)
Lemma wd_disjoint_from_above : forall W a n B, Forall (fun iv : Z * Z => B <= fst iv) W -> a + n <= B ->
  disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n B FW H; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in FW as [F1 F2]. cbn [fst] in F1. split; [lia| exact (IH a n B F2 H)].
Qed.

(**          's cells ride through stores above the image (11-15 A_wdsiteA.v:219) *)
Lemma wd_aef_cells_munch : forall W m m' (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' ->
  wmono psegs m m' -> Forall (fun iv : Z * Z => AddrAU.img_hi <= fst iv) W -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (E1 & E2 & E3 & rest & RL & E4) MU WM FW. unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [eapply rw_cells_transport; [exact E1| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E2| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E3| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  exists rest. split; [exact RL|].
  eapply rw_cells_transport; [exact E4| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)].
  (* speed (    ;          ): the CB 4096 extent cell by change, not cbn (cbn over the unary 4096 was 3.2 s u) *)
  match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 end. lia.
Qed.

Section DPrimeSiteAProof.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable srep_defA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA).

  (** the slot's re-file after an in-place call (             ) *)
  Hypothesis REFILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileS.refile_defA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  (** the call (the placed AU ZdStmt2A.deflatePrime_stmtA); the library's deflate streams are ZdRepA's *)
  Hypothesis PRIME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.deflatePrime_stmtA.
  Hypothesis SREP_DA : forall m L HA pv z ds,
    srep_defA m L HA pv z ds <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds.

  (** a whole library call on a K_DEF slot with its free stack [lo, sp) (11-15 A5_tuneA.v:240, ported paths) *)
  Lemma callpre5 : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ds hn pv lo sp STK (ra : word) (fc : bv 32),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA m d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pws c) LA LBL HA ->
    (slot < 16)%N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hn |} ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pws c) 0 = pv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F <= lo -> 16 <= STK -> lo + STK <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A + STK <= sp -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA pv z ds
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_preA m lo (wz sp) ra fc STK
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.stk_apartA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ds lo (wz sp)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_fpA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ds (wz sp) STK
    /\ (exists bi, In bi (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) /\ pv = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bi + 16 /\ 16 + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bi).
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ds hn pv lo sp STK ra fc AOK FP MO LX SLT NTH PWS LO1 S16 LSP SPW SPS SP16 RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof LX as (_ & (_ & SLOTS) & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold slot_repA in SR. cbn [h_kind h_p h_n kind_ofA] in SR. destruct SR as (_ & _ & ILA & SRD).
    pose proof ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InA5; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (def_blksA ds) -> bmapA (d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E). }
    assert (SLC : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b ->
                  0 < n ->
                  shz psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P n
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n).
    { intros [[pb Ab] kb] Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
      exact (A_ksiteA.blk_factsK AI _ _ _ _ m pb Ab kb P n HP (In_LBa_l _ _ _ _ Hb) X1 X2 X3). }
    split; [exact (proj1 (SREP_DA _ _ _ _ _ _) SRD)|].
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_preA. rewrite unsigned_lit by lia.
      split; [exact MI|]. split; [exact RT|].
      split.
      { destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK0 ltac:(lia)) as [X _].
        exact (proj2 (stk_split psegs m (ac_lo F) lo sp X ltac:(lia))). }
      split; [lia|]. split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS]. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.stk_apartA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.strm_ivlsA.
      rewrite unsigned_lit by lia. constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsA5. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X). lia. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_fpA. rewrite unsigned_lit by lia.
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMG6A_RLO,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMG6A_RLEN; exact FIMG|].
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMGSH6A_RLO,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMGSH6A_RLEN; exact FIMGS|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
      split.
      - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
      - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3). }
    exact ILA.
  Qed.

  (** a whole call wrote only inside [W] (the stream's footprint X) and the free stack [lo, sp): every client address at
      sp outside X is kept (11-15 A5_tuneA.v:314, ported paths) *)
  Lemma callframe5 : forall F RNG s LA LBL m m' (X : Z -> Prop) (W : list (Z * Z)) lo sp,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (W ++ [(lo, sp)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> X a) W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F <= lo -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F ->
    forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) sp a -> ~ X a ->
      m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None).
  Proof.
    intros F RNG s LA LBL m m' X W lo sp AOK HP MU WM FW LO1 SPS a Ha HC NX.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    split; [| intros Y; exact (WM _ Y)].
    apply MU. rewrite Mem.wa_unsigned by lia. apply outside_app5.
    - clear - FW NX. induction FW as [|[l h] W' H1 _ IH]; cbn [outside]; [exact I|].
      split; [intros R; exact (NX (H1 a R))| exact IH].
    - cbn [outside]. split; [| exact I]. intros R.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr in HC.
      destruct HC as [H|[(iv & Hiv & Hr)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
      + lia.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, HIGHMEM_LO in *. lia.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (_ & _ & X1).
        lia.
      + assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [X1|[(iv & Hiv & Hr)|(cls & FA & fn & Hin & Hr)]]; [lia| |].
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as X2.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia.
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (X1 & _ & X2).
            cbn in X1, X2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in R.
        rewrite Z.shiftr_div_pow2 in R by lia. change (2 ^ 3) with 8 in R. unfold HIGHMEM_LO in *.
        clear - R A47 ALO AL LO1. Z.div_mod_to_equations. lia.
  Qed.

  (** ... and the heap rides through it (AI_frame) (11-15 A5_tuneA.v:350, ported paths) *)
  Lemma callheap5 : forall F RNG s LA LBL m m' (W : list (Z * Z)) lo sp,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (W ++ [(lo, sp)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
    Forall (fun iv : Z * Z => exists b, In b (LA ++ LBL) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b) W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F <= lo <= sp -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F ->
    AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) m'.
  Proof.
    intros F RNG s LA LBL m m' W lo sp AOK HP MU WM FW LO1 SPS.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
    apply Forall_app. split.
    - eapply Forall_impl; [| exact FW]. intros [l h] (b & Hb & B1 & B2). cbn [fst snd] in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range. right; left.
      exists (to_ablock b). split; [apply In_LBa_l; apply in_or_app; right; exact Hb|].
      destruct b as [[pb Ab] kb]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    - constructor; [| constructor]. cbn [fst snd].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range. left. left. unfold ARM_STACK_A in *. lia.
  Qed.

  (** THE SITE: deflatePrime from sp = ac_sp F, its free stack [ac_lo F, ac_sp F), then the slot re-filed at hn *)
  Theorem deflatePrime_siteO_r2_proof : deflatePrime_siteO_r2_stmt LIB hp AI glob_shzA.
  Proof.
    intros F RNG d s m c slot z ds hnv bits value
           x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MC DI SLT NTH RBT RVL CK1 CK2 SZ0 RA FC.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (pv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0).
    (* ---- the slot's stream at m, and what the call asks of it (callpre5) ---- *)
    destruct (callpre5 F RNG d s m c LA LBL errv HA slot z ds hnv pv (ac_lo F) (ac_sp F)
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.PRIME_STACK_A x1 fc AOK FP MO LX SLT NTH eq_refl)
      as (SR & ZP & SA & ZF & _);
      [ lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.PRIME_STACK_A; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.PRIME_STACK_A, ARM_STACK_A in *; lia
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.PRIME_STACK_A, ARM_STACK_A in *; lia
      | lia | clear - A32; Z.div_mod_to_equations; lia | exact RA | exact FC | ].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m ds bits value) as [ds' rcv] eqn:ETU.
    (* ==== deflatePrime(s, bits, value) (PRIME) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { eapply (PRIME RNG (bmapA (d_blocks d) LBL) HA m FR fc) with (lo := ac_lo F) (pv := pv) (z := z)
        (ds := ds) (bits := bits) (value := value);
        [ exact SR | exact ZP | exact SA | exact ZF | exact RBT | exact RVL | exact CK1 | exact CK2 ]. }
    cbv beta. intros ms9 PO9. rewrite ETU in PO9. cbv beta iota in PO9.
    destruct PO9 as (t0p & t1p & t2p & a1p & a2p & a3p & a4p & a5p & a6p & a7p & t3p & t4p & t5p & t6p & fc9 & m9
                     & -> & FRM9 & RCR9 & MUK9 & WMK9 & MI9 & RT9 & ST9 & SZ9 & SREP9).
    rewrite (MState.unsigned_lit (ac_sp F)) in MUK9, ST9, SZ9
      by (clear - AAB AB47 ALO ALS AL; unfold ARM_STACK_A in *; lia).
    set (LK := bmapA (d_blocks d) LBL) in *.
    (* ---- the call's write set: the stream's blocks, the free stack [ac_lo F, ac_sp F) ---- *)
    assert (BLKK : forall b blk, In b (def_blksA ds) -> LK b = Some blk -> In blk LBL)
      by (intros b blk _ E; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E)).
    assert (FWP : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> A_refileS.strm_XA LK pv ds a)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA LK (def_blksA ds))).
    { apply blk_ivlsA5. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
      split; [exact Hb|]. split; [exact E| exact Ha]. }
    assert (FWBP : Forall (fun iv : Z * Z => exists b, In b (LA ++ LBL) /\ ab3_addr b <= fst iv
                                             /\ snd iv <= ab3_addr b + ab3_size b)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA LK (def_blksA ds))).
    { apply blk_ivlsA5. intros b blk Hb E. exists blk.
      split; [apply in_or_app; right; exact (BLKK b blk Hb E)| cbn [fst snd]; lia]. }
    assert (FWLP : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrAU.img_hi <= fst iv)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA LK (def_blksA ds))).
    { apply blk_ivlsA5. intros b blk Hb E. cbn [fst snd].
      pose proof (blkA_range AI _ _ _ F LA LBL m blk HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLKK b blk Hb E))) as (X1 & _ & X2).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in X1. clear - X1 X2. lia. }
    pose proof (callframe5 F RNG s LA LBL m m9 _ _ (ac_lo F) (ac_sp F) AOK HP MUK9 WMK9 FWP
                  ltac:(lia) ltac:(lia)) as ZPC9.
    pose proof (callheap5 F RNG s LA LBL m m9 _ (ac_lo F) (ac_sp F) AOK HP MUK9 WMK9 FWBP
                  ltac:(clear - ALS; unfold ARM_STACK_A in *; lia) ltac:(lia)) as HP9.
    assert (AEF9 : aef_cells psegs PAEF_BLOCK PAEF_EXT m9 d).
    { eapply (wd_aef_cells_munch _ m m9 d AEF MUK9 WMK9).
      apply Forall_app. split; [eapply Forall_impl; [| exact FWLP]; intros iv X; exact (proj2 X)|].
      constructor; [cbn [fst snd]; lia| constructor]. }
    (* ---- the slot re-filed at hnv (REFILE) ---- *)
    destruct (REFILE F RNG d s m m9 c LA LBL errv HA slot z z ds ds' hnv hnv pv (ac_sp F)
                AOK MO LX DI SLT NTH eq_refl
                ltac:(clear - ALS; unfold ARM_STACK_A in *; lia) ltac:(lia)
                ZPC9 HP9 AEF9 MI9 RT9 ST9 (proj2 (SREP_DA _ _ _ _ _ _) SREP9)
                (dprime14_blks _ _ _ _ _ ETU) (or_introl (dprime14_gzhead _ _ _ _ _ ETU)))
      as (MO9p & PRK9 & DI9 & LX9).
    { intros D. apply (A_deffU.dho_hpk _ _ ds ds'); [| exact D].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_deffU.hpk_prime14 ds bits value) as X.
      rewrite ETU in X. exact X. }
    set (Dp := A_refileS.refile_dA d slot z ds' hnv) in *.
    assert (MO9 : MemInvAo LIB hp AI glob_shzA F RNG Dp s m9 c LA LBL errv) by exact MO9p.
    clear MO9p.
    pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG Dp s m9 c)
                  (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO9)))) as MC9.
    (* ---- the post ---- *)
    unfold dprime_postA_r2. rewrite ETU. cbv beta iota zeta.
    exists t0p, t1p, t2p, a1p, a2p, a3p, a4p, a5p, a6p, a7p, t3p, t4p, t5p, t6p, fc9, m9.
    split; [reflexivity|]. split; [exact FRM9|]. split; [exact RCR9|].
    split; [exact MC9|]. split; [exact DI9| exact PRK9].
  Qed.
End DPrimeSiteAProof.
