(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (         ,               M2,           ;            retarget_r5 +            , REVIEW lines decided in                    ): the R-segment range [       ,        ) of ACI_R is spelled in the canonical AU form [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000) (sites/au/AsanLawsA_r2 ed.2; = A_mnPenvA.pv_bytes' right disjunct; AU seg0 =         ..        , same values; retarget_r5's f___do_fini + 0x70 suggestion is a bound, not code). *)
(*        (J2-W, main() on ASan, the read loop r0,           ): cli.c's read loop (Spec/Driver.read_all's
   mloop over read_loop_body) against main's machine loop, by induction on the fuel.
   - The model's iteration starts with the grow test. The machine has two loop heads: READ (main + 0xcc, the model
     after a grow test that did not grow: len < cap) and GROW (main + 0x94, len = cap). mn_loop_inv is the pair.
   - mn_read_part: READ -> read; error -> fprintf + exit(2); 0 bytes -> DONE; n bytes -> memcpy(buf + len, stage, n)
     -> READ or GROW. mn_iter_G: GROW -> too big (fprintf + exit(2)) or malloc(2 cap), memcpy(new, old, cap),
     free(old) -> READ. The buffer's bytes ride in rd_binv: the content's bytes, then junk, cap bytes in all.
   - mn_loop: the loop's post (mn_loop_post): RdExit at exit's entry (amain_postA, code 2), RdDone at DONE. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require DrvAgree Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mainStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnDiagA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWUA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWRA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrE.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le.
Local Notation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
Local Notation astate := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate.
Local Notation aptr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation rd_st := (@Driver.rd_st aptr).
Local Notation rd_result := (@Driver.rd_result aptr).
Local Notation mkRd := (@Driver.mkRd aptr).
Local Notation IO := (Driver.io_S psa_so set_so_psa).
Local Notation AIMG_HI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI.

(** the buffer sizes the loop reaches: 64 KiB doubled up to 64 MiB *)
Definition mn_caps : list Z :=
  [65536; 131072; 262144; 524288; 1048576; 2097152; 4194304; 8388608; 16777216; 33554432; 67108864].

Lemma mn_caps_bound : forall cap, In cap mn_caps -> 65536 <= cap <= 2 ^ 26.
Proof. intros cap H. unfold mn_caps in H. repeat (destruct H as [<-|H]; [lia|]). destruct H. Qed.

Lemma mn_caps_dbl : forall cap, In cap mn_caps -> cap < 2 ^ 26 -> In (2 * cap) mn_caps.
Proof. intros cap H HL. unfold mn_caps in *. repeat (destruct H as [<-|H]; [cbv [In]; lia|]). destruct H. Qed.

(** the buffer at A: the content's bytes, then junk; cap bytes *)
Definition rd_binv (m : mem) (A cap : Z) (content : list Z) : Prop :=
  exists cb rest : list byte, content = map bv_unsigned cb /\ (length cb + length rest)%nat = Z.to_nat cap
    /\ rw_cells psegs m A [CB (Z.to_nat cap) (cb ++ rest)].

Lemma cb_len : forall (m : mem) A n bs, rw_cells psegs m A [CB n bs] -> length bs = n.
Proof. intros m A n bs [[W _] _]. cbn in W. destruct W as [W _]. exact W. Qed.

Lemma binv_split : forall (m : mem) A cap content k,
  rd_binv m A cap content -> 0 <= k -> zlength content + k <= cap ->
  exists cb rest, content = map bv_unsigned cb /\ (length cb + length rest)%nat = Z.to_nat cap
    /\ rw_cells psegs m A [CB (length cb) cb]
    /\ rw_cells psegs m (A + Z.of_nat (length cb)) [CB (Z.to_nat k) (firstn (Z.to_nat k) rest)]
    /\ rw_cells psegs m (A + Z.of_nat (length cb) + k) [CB (length rest - Z.to_nat k) (skipn (Z.to_nat k) rest)].
Proof.
  intros m A cap content k (cb & rest & E & LN & RW) HK HC.
  assert (LC : zlength content = Z.of_nat (length cb)) by (rewrite E; unfold zlength; rewrite length_map; reflexivity).
  exists cb, rest. split; [exact E|]. split; [exact LN|].
  destruct (cb_split2 m A (Z.to_nat cap) (length cb) (cb ++ rest) ltac:(rewrite length_app; lia) ltac:(lia) RW) as [R1 R2].
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in R1.
  rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O, app_nil_l in R2.
  replace (Z.to_nat cap - length cb)%nat with (length rest) in R2 by lia.
  destruct (cb_split2 m (A + Z.of_nat (length cb)) (length rest) (Z.to_nat k) rest eq_refl ltac:(lia) R2) as [R3 R4].
  split; [exact R1|]. split; [exact R3|].
  replace (A + Z.of_nat (length cb) + k) with (A + Z.of_nat (length cb) + Z.of_nat (Z.to_nat k)) by lia. exact R4.
Qed.

Lemma binv_join_copy : forall (m : mem) A cap cb rest bs,
  (length cb + length rest)%nat = Z.to_nat cap -> (length bs <= length rest)%nat ->
  rw_cells psegs m A [CB (length cb) cb] -> rw_cells psegs m (A + Z.of_nat (length cb)) [CB (length bs) bs] ->
  rw_cells psegs m (A + Z.of_nat (length cb) + Z.of_nat (length bs)) [CB (length rest - length bs) (skipn (length bs) rest)] ->
  rd_binv m A cap (map bv_unsigned cb ++ map bv_unsigned bs).
Proof.
  intros m A cap cb rest bs LN LB R1 R2 R3.
  exists (cb ++ bs), (skipn (length bs) rest). split; [rewrite map_app; reflexivity|].
  split; [rewrite length_app, length_skipn; lia|].
  pose proof (cb_join2 m A (length cb) (length bs) cb bs eq_refl eq_refl R1 R2) as R12.
  replace (A + Z.of_nat (length cb) + Z.of_nat (length bs)) with (A + Z.of_nat (length cb + length bs)) in R3 by lia.
  pose proof (cb_join2 m A (length cb + length bs) (length rest - length bs) (cb ++ bs) (skipn (length bs) rest)
                ltac:(rewrite length_app; reflexivity) ltac:(rewrite length_skipn; reflexivity) R12 R3) as R.
  replace (Z.to_nat cap) with (length cb + length bs + (length rest - length bs))%nat by lia. exact R.
Qed.

Lemma binv_join_grow : forall (m : mem) A' cap cb rest tail,
  0 <= cap -> (length cb + length rest)%nat = Z.to_nat cap -> length tail = Z.to_nat cap ->
  rw_cells psegs m A' [CB (Z.to_nat cap) (cb ++ rest)] -> rw_cells psegs m (A' + cap) [CB (Z.to_nat cap) tail] ->
  rd_binv m A' (2 * cap) (map bv_unsigned cb).
Proof.
  intros m A' cap cb rest tail HC LN LT R1 R2.
  exists cb, (rest ++ tail). split; [reflexivity|]. split; [rewrite length_app; lia|].
  replace (A' + cap) with (A' + Z.of_nat (Z.to_nat cap)) in R2 by lia.
  pose proof (cb_join2 m A' (Z.to_nat cap) (Z.to_nat cap) (cb ++ rest) tail ltac:(rewrite length_app; lia) LT R1 R2) as R.
  rewrite <- app_assoc in R. replace (Z.to_nat (2 * cap)) with (Z.to_nat cap + Z.to_nat cap)%nat by lia. exact R.
Qed.

Lemma lb_remove_notin : forall (p : aptr) LB, ~ In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids LB) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove p LB = LB.
Proof.
  intros p LB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids.
  induction LB as [|[[q|c] A n] LB IH]; intros H; [reflexivity| |]; cbn in H |- *.
  - destruct (N.eqb_spec q p) as [->|NE]; [exfalso; apply H; left; reflexivity|]. cbn. f_equal. apply IH.
    intros X. apply H. right. exact X.
  - f_equal. apply IH. exact H.
Qed.

Lemma lb_remove_grow : forall (p p' : aptr) A A' n n' LF,
  List.NoDup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids (HB p' A' n' :: HB p A n :: LF)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove p (HB p' A' n' :: HB p A n :: LF) = HB p' A' n' :: LF.
Proof.
  intros p p' A A' n n' LF ND.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids in ND. cbn in ND.
  inversion ND as [|x l H1 ND2]; subst. inversion ND2 as [|y l2 H2 ND3]; subst.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove. cbn.
  destruct (N.eqb_spec p' p) as [E|NE]; [subst; exfalso; apply H1; left; reflexivity|].
  rewrite N.eqb_refl. cbn. f_equal. apply (lb_remove_notin p LF). exact H2.
Qed.

Section MnLoop.
  Context {rc : runConstT}.

  (** the machine prefix of a model step, and a bind whose first step's post is the rest *)
  Lemma mpre : forall {X} RNG (c : Monad.M PStateA X) (s : PStateA) Q ms,
    evtF psegs RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros X RNG c s Q ms H. unfold implMDA.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'. exact H'.
  Qed.

  Lemma implMDA_bindK : forall {X Y} RNG (ma : Monad.M PStateA X) (f : X -> Monad.M PStateA Y) (s : PStateA) Q ms,
    implMDA RNG ma s (fun a s' RNG' ms' => implMDA RNG' (f a) s' Q ms') ms -> implMDA RNG (mbind ma f) s Q ms.
  Proof.
    intros X Y RNG ma f s Q ms H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind; [exact H|].
    intros a s' RNG' ms' H'. exact H'.
  Qed.

  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable exit_kitA : mem -> Prop.
  Variables (L : alayout) (usp lo : Z) (m1 : mem) (RNG0 : footprint) (st1 : astate) (LB1 : list ablock) (so0 : stdout_st).
  Hypothesis HUSP : HIGHMEM_LO <= lo /\ ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A /\ usp mod 16 = 0
                    /\ usp + 192 <= 2 ^ 47.
  Hypothesis HRSTK : rng RNG0 lo (usp + -48 - lo).
  Hypothesis HRSTKS : rng RNG0 (shadow_of lo) (shadow_of (usp - 128) - shadow_of lo).
  Hypothesis HRTOP : rng RNG0 lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo).
  Hypothesis HRIMG : rng RNG0 AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
  Hypothesis HRIMGS : rng RNG0 (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_STAGE : exists iv, In iv CI /\ fst iv <= A_STG_WLO /\ A_STG_WHI <= snd iv.
  Hypothesis ACI_EFILE : exists iv, In iv CI /\ fst iv <= RSTDERR /\ RSTDERR + 232 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis HRESV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV.
  Hypothesis H1_heap : AHEAPa L RNG0 st1 LB1 m1.
  Hypothesis H1_rt : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1.
  Hypothesis H1_shz : shz psegs m1 A_READ_STAGE A_READ_STAGE_LEN.
  Hypothesis H1_shw : shw psegs m1 A_STG_WLO (A_STG_WHI - A_STG_WLO).
  Hypothesis H1_stderr : stderr_wfile0A m1.   (*         B7: the diagnostics' stderr form *)
  Hypothesis H1_stdout : stdout_file m1 so0.
  Hypothesis H1_exit : exit_kitA m1.
  (** the stderr GOT slot and the [stderr] const (RELRO, unwritten: their bytes are the image's) *)
  Hypothesis H1_got : rw_cells psegs m1 A_GOT_STDERR [C8 (wz A_STDERR_CONST)]
                      /\ rw_cells psegs m1 A_STDERR_CONST [C8 (wz RSTDERR)].
  Hypothesis EK : forall m m', exit_kitA m -> stderr_file m' -> DrvAgree.magree psegs (mn_ekeep AI) m m' -> exit_kitA m'.
  Hypothesis AFPR : afprintf_diag_stmtA.
  (** the unwinder at the grow's malloc and free (main keeps no frame pointer) *)
  Hypothesis UM2 : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_MN_M2_RA]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UMZ : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UFR : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; A_MN_READ]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Hypothesis UFZ : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  (** the loop's fixed registers, fd, argv[1] (its string, for the read-error message) and the other live blocks *)
  Variables (gp s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (fd P1 : Z) (path : list Z) (LF : list ablock).
  Hypothesis HFD : 3 <= fd <= 4096.
  Hypothesis HP1 : usp + 8 <= P1.
  Hypothesis HPATH : afdiag_str RNG0 m1 P1 path lo (usp - 128).
  (**         B7: the stack-protector cells at m1, for the diagnostics (A_mnBrE.mn_diag_br) *)
  Variable canary : word.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= ssp_guard /\ ssp_guard + 8 <= snd iv.
  Hypothesis H1_ssp : rw_cells psegs m1 got_ssp [C8 (wz ssp_guard)] /\ rw_cells psegs m1 ssp_guard [C8 canary].
  (**         B7 gap 3: main's literals' shadow at m1, for the diagnostics (A_mnBrE.mn_diag_br) *)
  Hypothesis ACI_R : forall a, AddrAU.seg0_lo <= a < AddrAU.seg0_hi + 0x1000 -> exists iv, In iv CI /\ fst iv <= a < snd iv.
  Hypothesis H1_cli : cli_strs_okA m1.
  Hypothesis HFRM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc.   (*         B7 gap 6: for the fprintf diagnostics *)
  Local Notation MRC := (mrc AI L usp lo m1 RNG0).
  Local Notation SP := (wz (usp + -128)).

  Lemma aci_stage0 : exists iv, In iv CI /\ fst iv <= A_READ_STAGE /\ A_READ_STAGE + A_READ_STAGE_LEN <= snd iv.
  Proof. destruct ACI_STAGE as (iv & IN & I1 & I2). exists iv. split; [exact IN|]. ul. Qed.

  Lemma usp_seg : HIGHMEM_LO <= usp - 128 /\ usp + 192 <= 2 ^ 47.
  Proof.
    destruct HUSP as (U0 & U1 & U2 & U3 & U4). unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2.
    split; lia.
  Qed.

  (** a live heap block's slice: its shadow zero, its 64-aligned shadow window writable, both in the footprint *)
  Lemma blk_io : forall RNG st LB (m : mem) p A k P len,
    AHEAPa L RNG st LB m -> In (HB p A k) LB -> A <= P -> P + len <= A + k -> 0 < len ->
    shz psegs m P len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P len /\ rng RNG P len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A k.
  Proof.
    intros RNG st LB m p A k P len HA IN H1 H2 H3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (NB & BR & RA & RS & ASH & WRB & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    pose proof BR as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX in NB.
    pose proof (@ATOP_hi rc) as AH.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with psegs in WRW.
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShzHeapA.shz_of_ablock_any; [exact ASH| lia| lia| | lia| lia| lia].
      clear - BM16. Z.div_mod_to_equations. lia. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|].
      split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|]. unfold shw. change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
        by (unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
      replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO));
        [exact WRW|].
      unfold nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RA| lia| lia]|].
    split; [| exact BR].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RRW| |];
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
      rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  Lemma mrc_blk : forall RNG st LB (m : mem) p A k, MRC RNG st LB m -> In (HB p A k) LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A k.
  Proof.
    intros RNG st LB m p A k (HP & _) IN.
    exact (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP IN))).
  Qed.

  (** read_stage's first n bytes as memcpy's source *)
  Lemma stg_io : forall RNG st LB (m : mem) (n : Z), MRC RNG st LB m -> 1 <= n <= 65536 ->
    shz psegs m A_READ_STAGE n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m A_READ_STAGE n
    /\ rng RNG A_READ_STAGE n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG A_READ_STAGE n.
  Proof.
    intros RNG st LB m n MR HN.
    pose proof (mrc_stage_shadow AI L usp lo m1 RNG0 ACI_STAGE H1_shz H1_shw RNG st LB m MR) as [SHZ SHW].
    pose proof MR as (_ & _ & _ & _ & _ & _ & _ & _ & FP).
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.shz_sub; [exact SHZ| | | |];
        unfold A_READ_STAGE, A_READ_STAGE_LEN; ul. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB; ul|].
      split; [ul|]. exists A_STG_WLO, A_STG_WHI. unfold A_STG_WLO, A_STG_WHI in *.
      split; [reflexivity|]. split; [reflexivity|]. split; [ul|]. split; [ul|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs. exact SHW. }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]| ul| ul]. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMGS| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]| |];
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
      rewrite ?shadow_of_div8 by ul; rewrite ?Z.shiftr_div_pow2 by (Z.div_mod_to_equations; ul);
      change (2 ^ 3) with 8; unfold SHB; Z.div_mod_to_equations; ul.
  Qed.

  (** the stderr GOT slot and const at a read-phase memory: RELRO stays unwritten *)
  Lemma mrc_got : forall RNG st LB (m : mem), MRC RNG st LB m ->
    rw_cells psegs m A_GOT_STDERR [C8 (wz A_STDERR_CONST)] /\ rw_cells psegs m A_STDERR_CONST [C8 (wz RSTDERR)].
  Proof.
    intros RNG st LB m (HP & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ H1_heap
                : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.relro_noneA m1) as R1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP
                : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.relro_noneA m) as R2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.relro_noneA in R1, R2.
    assert (AG : DrvAgree.magree psegs (fun a => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO <= a
                                                 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI) m1 m).
    { intros a Ha Hr. assert (E : m (Mem.wa a) = m1 (Mem.wa a)) by (rewrite (R1 a Hr), (R2 a Hr); reflexivity).
      split; [exact E|]. unfold wview. rewrite E. exact (fun W => W). }
    destruct H1_got as [G1 G2].
    split; (eapply DrvAgree.rw_cells_magree; [exact AG| eassumption|]); intros a Ha; cbn [cells_size csize] in Ha;
      unfold A_GOT_STDERR, A_STDERR_CONST, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI in *; lia.
  Qed.

  (** a shadow fact across an agreement on its shadow bytes *)
  Lemma shz_magreeK : forall (K : Z -> Prop) (m m' : mem) p len, DrvAgree.magree psegs K m m' -> 0 <= p -> 0 < len ->
    shz psegs m p len -> (forall x, shadow_of p <= x < shadow_of p + Z.of_nat (nshz p len) -> K x) -> shz psegs m' p len.
  Proof.
    intros K m m' p len KP HP HL (r & Hr & H) HX. exists r. split; [exact Hr|]. unfold u8ro in *.
    eapply DrvAgree.bytes_at_magree; [exact KP| exact H|].
    assert (LEN : length (shz_bytes p len r) = nshz p len).
    { unfold shz_bytes. rewrite length_app, repeat_length. cbn [length]. pose proof (nshz_pos p len HP HL). lia. }
    rewrite LEN. exact HX.
  Qed.

  (**         (the release path): StderrW0A.str_slackA_keep across fpk, for a string above ATOP (argv's) *)
  Lemma str_slackA_keepK : forall (K : Z -> Prop) Lz RNG RNG' (m m' : mem) P E,
    DrvAgree.magree psegs K m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lz RNG RNG' -> ATOP <= P ->
    (forall a, E <= a < E + (- E) mod 8 -> K a) -> str_slackA RNG m P E -> str_slackA RNG' m' P E.
  Proof.
    intros K Lz RNG RNG' m m' P E AG FK HP HK (slack & SL & B & R & H). exists slack.
    split; [exact SL|].
    split; [| split; [| exact H]].
    - eapply DrvAgree.bytes_at_magree; [exact AG| exact B|]. intros a Ha. apply HK. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FK| exact R|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop. exact HP.
  Qed.

  (** argv[1] as fprintf's %s argument at a read-phase memory, from the memory after the prologue *)
  Lemma mrc_afstr : forall RNG st LB (m : mem), MRC RNG st LB m -> afdiag_str RNG m P1 path lo (usp - 128).
  Proof.
    intros RNG st LB m (_ & _ & _ & _ & _ & KP & _ & _ & FP).
    destruct HPATH as (B & FA & ZL & SZ & R & WR & AW & SL & SEP & IH & PH).
    pose proof (str_slackA_bound _ _ _ _ SL) as SLB.
    destruct HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    unfold zlength in *.
    split.
    { eapply DrvAgree.bytes_at_magree; [exact KP| exact B|]. intros a Ha. left.
      rewrite length_app, length_map in Ha. cbn [length] in Ha. lia. }
    split; [exact FA|]. split; [exact ZL|].
    split.
    { eapply shz_magreeK; [exact KP| lia| unfold zlength; lia| exact SZ|]. intros x Hx. unfold zlength in Hx.
      rewrite shadow_of_div8 in Hx by lia. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
      change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
      right. right. exists (8 * (x - SHB)). split.
      - left. unfold SHB in *. Z.div_mod_to_equations. lia.
      - rewrite shadow_of_div8 by (unfold SHB in *; Z.div_mod_to_equations; lia).
        rewrite Z.mul_comm, Z.div_mul by lia. lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact R| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]|].
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact WR| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]. }
    split.
    { (*         B7 gap 3 (b): the string's hull lies above main's frame, so its shadow rides KP *)
      eapply asan_win_magreeA; [exact KP| exact AW| unfold zlength; lia|]. intros a Ha. unfold zlength in Ha.
      right. right. exists a. split; [left; Z.div_mod_to_equations; lia| reflexivity]. }
    split.
    { (*         B7 gap 4: the slack lies above main's frame too *)
      eapply str_slackA_keepK; [exact KP| exact FP| lia| | exact SL]. intros a Ha. left. unfold zlength in *. lia. }
    split; [exact SEP|]. split; [exact IH| exact PH].
  Qed.

  (** the memcpy interceptor's write set and a heap block's other cells *)
  Lemma mn_sw : shadow_of (usp + -128 - 4096) = (usp + -128 - 4096) / 8 + SHB
                /\ Z.of_nat (nshz (usp + -128 - 4096) 4096) = 512.
  Proof.
    destruct HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    pose proof (@ATOP_lo rc) as AL.
    split; [apply shadow_of_div8; ul|].
    unfold nshz. rewrite !Z.shiftr_div_pow2 by ul. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; ul). Z.div_mod_to_equations; ul.
  Qed.

  Lemma mc_keep : forall (m m' : mem) dst (n : nat) a cs,
    munch [(dst, dst + Z.of_nat n); (usp + -128 - 4096, usp + -128);
           (shadow_of (usp + -128 - 4096), shadow_of (usp + -128 - 4096) + Z.of_nat (nshz (usp + -128 - 4096) 4096))] m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk a (a + Z.of_nat (cells_size cs)) ->
    (a + Z.of_nat (cells_size cs) <= dst \/ dst + Z.of_nat n <= a) ->
    rw_cells psegs m a cs -> rw_cells psegs m' a cs.
  Proof.
    intros m m' dst n a cs MU BK SEP RW.
    destruct mn_sw as [SH0 NS].
    destruct HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.rw_cells_munchD; [exact RW| exact MU|].
    cbn [disjoint_from]. rewrite SH0, NS. unfold SHB. repeat split; Z.div_mod_to_equations; ul.
  Qed.

  (** a block's bytes across a read's post (cells above the image, below the heap's top) *)
  Lemma binv_keepH : forall (m m' : mem) A k content,
    (forall a cs, AIMG_HI <= a -> a + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegs m a cs -> rw_cells psegs m' a cs) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A k -> rd_binv m A k content -> rd_binv m' A k content.
  Proof.
    intros m m' A k content HK (BK & B0 & BT & _) (cb & rest & E & LN & RW).
    exists cb, rest. split; [exact E|]. split; [exact LN|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_lin _ _ BK) as BL.
    apply HK; [lia| cbn [cells_size csize]; lia| exact RW].
  Qed.

  (** a block's bytes across an allocator call that keeps the block *)
  Lemma binv_pres : forall LBp sp (m m' : mem) q A k content,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI LBp sp m m' -> In (HB q A k) LBp ->
    0 <= A -> A + k < 2 ^ 64 -> rd_binv m A k content -> rd_binv m' A k content.
  Proof.
    intros LBp sp m m' q A k content PR IN HA HK (cb & rest & E & LN & RW).
    exists cb, rest. split; [exact E|]. split; [exact LN|].
    eapply (DrvAgree.rw_cells_magree psegs (fun a => A <= a < A + k)); [| exact RW|].
    - intros a Ha Hr. apply PR; [exact Ha|]. right. right. left. exists (HB q A k). split; [exact IN| cbn; lia].
    - intros a Ha. cbn [cells_size csize] in Ha. lia.
  Qed.

  (** the loop's model, its grow test and its read part (Spec/Driver.read_loop_body's text) *)
  Definition mn_body : rd_st -> Monad.M PStateA (rd_st + rd_result) :=
    Driver.read_loop_body IO (amallocD RESV) afreeD A_READ_STAGE fd path.

  Definition rl_g (st : rd_st) : Monad.M PStateA (option rd_st) :=
    let len := zlength (Driver.rd_content st) in
    if len =? Driver.rd_cap st then
      if Driver.MAX_INPUT <=? Driver.rd_cap st then
        Driver.io_diag IO Driver.DTooBig ;;; mret None
      else
        nb <- amallocD RESV (Driver.rd_cap st * 2) ;;
        match nb with
        | None => Driver.io_diag IO Driver.DOom ;;; mret None
        | Some nb' => afreeD (Driver.rd_buf st) ;;; mret (Some (mkRd nb' (Driver.rd_cap st * 2) (Driver.rd_content st)))
        end
    else mret (Some st).

  Definition rl_k (len : Z) (g : option rd_st) : Monad.M PStateA (rd_st + rd_result) :=
    match g with
    | None => mret (inr Driver.RdExit)
    | Some st1 =>
        let want0 := Driver.rd_cap st1 - len in
        let want := if 65536 <? want0 then 65536 else want0 in
        a <- msys (NRead fd A_READ_STAGE want) (dec_read A_READ_STAGE want) ;;
        match a with
        | RdErr _ => Driver.io_diag IO (Driver.DReadError path) ;;; mret (inr Driver.RdExit)
        | RdData bs =>
            if (length bs =? 0)%nat then mret (inr (Driver.RdDone (Driver.rd_buf st1) (Driver.rd_content st1)))
            else mret (inl (mkRd (Driver.rd_buf st1) (Driver.rd_cap st1) (Driver.rd_content st1 ++ Driver.u8s_of_bytes bs)))
        end
    end.

  Lemma mn_body_eq : forall st, mn_body st = mbind (rl_g st) (rl_k (zlength (Driver.rd_content st))).
  Proof. intros st. reflexivity. Qed.

  (** READ (main + 0xcc): s1 = the buffer, s3 = len < s5 = cap *)
  Definition mn_rd_at (st : rd_st) (s : PStateA) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (A : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 t3 t4 t5 t6 : word) (m : mem),
      ms = MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz 2) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                   (wz P1) (wz (zlength (Driver.rd_content st))) (wz fd) (wz (Driver.rd_cap st)) (wz A_MN_STAGE) s7
                   s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz A_MN_READ) fc None m (seg_rom psegs)
      /\ MRC RNG (psa_m s) (HB (Driver.rd_buf st) A (Driver.rd_cap st) :: LF) m
      /\ rd_binv m A (Driver.rd_cap st) (Driver.rd_content st) /\ psa_so s = so0
      /\ In (Driver.rd_cap st) mn_caps /\ zlength (Driver.rd_content st) < Driver.rd_cap st.

  (** GROW (main + 0x94): len = cap, s7 = the buffer *)
  Definition mn_gr_at (st : rd_st) (s : PStateA) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (A : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
      ms = MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz 2) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                   (wz P1) (wz (Driver.rd_cap st)) (wz fd) (wz (Driver.rd_cap st)) (wz A_MN_STAGE) (wz A)
                   s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz A_MN_GROW) fc None m (seg_rom psegs)
      /\ MRC RNG (psa_m s) (HB (Driver.rd_buf st) A (Driver.rd_cap st) :: LF) m
      /\ rd_binv m A (Driver.rd_cap st) (Driver.rd_content st) /\ psa_so s = so0
      /\ In (Driver.rd_cap st) mn_caps /\ zlength (Driver.rd_content st) = Driver.rd_cap st.

  (** DONE (main + 0xf4): read gave 0 *)
  Definition mn_done_at (p : aptr) (content : list Z) (s : PStateA) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (A cap : Z) (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
      ms = MS (mkR ra SP gp (wz RATP_A) t0 t1 t2 (wz 2) (wz A) (wz 0) a1 a2 a3 a4 a5 a6 a7
                   (wz P1) (wz (zlength content)) (wz fd) (wz cap) (wz A_MN_STAGE) (wz 0) s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz A_MN_DONE) fc None m (seg_rom psegs)
      /\ MRC RNG (psa_m s) (HB p A cap :: LF) m /\ rd_binv m A cap content /\ psa_so s = so0
      /\ In cap mn_caps /\ zlength content < cap.

  Definition mn_loop_inv (st : rd_st) (s : PStateA) (RNG : footprint) (ms : machine_state) : Prop :=
    mn_rd_at st s RNG ms \/ mn_gr_at st s RNG ms.

  Definition mn_loop_post (r : rd_result) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    match r with
    | Driver.RdExit => amain_postA exit_kitA lo 2 s' RNG' ms'
    | Driver.RdDone p content => mn_done_at p content s' RNG' ms'
    end.

  Definition mn_iter_post (r : rd_st + rd_result) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    match r with inl st' => mn_loop_inv st' s' RNG' ms' | inr v => mn_loop_post v s' RNG' ms' end.

  (** the read part: from READ *)
  Lemma mn_read_part : forall p cap content s RNG ms,
    mn_rd_at (mkRd p cap content) s RNG ms ->
    implMDA RNG (rl_k (zlength content) (Some (mkRd p cap content))) s mn_iter_post ms.
  Proof.
    intros p cap content s RNG ms (A & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s7 & t3 & t4 & t5 & t6 & m
                                    & -> & MR & BV & SO & CAPS & HLT).
    cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content] in *.
    pose proof (mn_caps_bound cap CAPS) as CBD.
    assert (ZL0 : 0 <= zlength content) by (unfold zlength; lia).
    pose proof (mrc_blk RNG (psa_m s) _ m p A cap MR (or_introl eq_refl)) as BR.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_lin _ _ (proj1 BR)) as BL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BL.
    pose proof (@ATOP_hi rc) as AH. pose proof usp_seg as USPh.
    assert (HW : 1 <= mn_want cap (zlength content) <= 65536)
      by (unfold mn_want; destruct (Z.ltb_spec 65536 (cap - zlength content)); lia).
    assert (HW2 : mn_want cap (zlength content) <= cap - zlength content)
      by (unfold mn_want; destruct (Z.ltb_spec 65536 (cap - zlength content)); lia).
    unfold rl_k. cbv beta iota zeta. cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content].
    change (if 65536 <? cap - zlength content then 65536 else cap - zlength content) with (mn_want cap (zlength content)).
    apply mpre.
    eapply (A_mn_r3 RNG _ usp gp (wz RATP_A) F fc A (zlength content) fd cap); [lia| lia|].
    apply evtF_done. cbv beta.
    apply implMDA_bindK.
    eapply (mn_read_br AI L usp lo m1 RNG0 st1 LB1 HUSP HRSTK HRIMG HRIMGS ACI_ERRNO ACI_STAGE H1_heap H1_rt H1_shz H1_shw
              RNG s _ m fd (mn_want cap (zlength content)) gp); [exact MR| lia| exact HW|].
    intros a m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MR2 HK DATA. cbv beta.
    pose proof (binv_keepH m m2 A cap content HK BR BV) as BV2.
    pose proof MR2 as (HP2 & _ & _ & _ & _ & _ & _ & _ & FP2).
    destruct a as [e|bs]; cbv beta iota.
    - (* read error: the diagnostic, exit(2) *)
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.read_ret].
      destruct (mrc_got RNG (psa_m s) _ m2 MR2) as [G1 G2].
      apply mpre.
      eapply (A_mn_r4e RNG _ usp gp (wz RATP_A) F fc).
      eapply (A_mn_eread RNG _ usp gp (wz RATP_A) F fc); [exact G1| exact G2|
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP2| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]|].
      apply evtF_done. cbv beta.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
      + eapply (mn_diag_br AI exit_kitA L usp lo m1 RNG0 st1 LB1 so0 HUSP HRSTK HRSTKS HRIMG HRIMGS ACI_ERRNO ACI_EFILE
                  ACI_FILE ACI_BUF H1_heap H1_rt H1_stderr H1_stdout H1_exit EK AFPR canary ACI_SSP H1_ssp ACI_R H1_cli
                  (Driver.DReadError path) RNG s _ m2);
          [exact MR2| exact SO| | exact HFRM].
        unfold afprintf_args. split; [reflexivity|].
        pose proof (mrc_afstr RNG (psa_m s) _ m2 MR2) as AF.
        pose proof AF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IH & PH).
        rewrite unsigned_lit by (unfold zlength in PH; lia). exact AF.
      + intros u s' RNG' ms' ET. cbv beta. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
        eapply evtF_mono; [exact (mn_etail_exit exit_kitA usp lo HUSP s' RNG' ms' ET)|].
        intros ms'' PO. exact PO.
    - destruct DATA as (LBS & BA).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.read_ret].
      destruct (Nat.eqb_spec (length bs) 0) as [E0|NE0]; cbv iota.
      + (* 0 bytes: DONE *)
        rewrite E0. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
        eapply (A_mn_r4d RNG _ usp gp (wz RATP_A) F fc).
        apply evtF_done. unfold mn_iter_post, mn_loop_post, mn_done_at.
        do 18 eexists. split; [reflexivity|].
        split; [exact MR2|]. split; [exact BV2|]. split; [exact SO|]. split; [exact CAPS| exact HLT].
      + (* n bytes: memcpy(buf + len, stage, n), then READ or GROW *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
        assert (HN : 1 <= Z.of_nat (length bs) <= 65536) by lia.
        assert (HLN : zlength content + Z.of_nat (length bs) <= cap) by lia.
        eapply (A_mn_r4c RNG _ usp gp (wz RATP_A) F fc (Z.of_nat (length bs))); [exact HN|].
        eapply (A_mn_r5 RNG _ usp gp (wz RATP_A) F fc A (zlength content) (Z.of_nat (length bs))); [lia| lia| lia| lia|].
        destruct (binv_split m2 A cap content (Z.of_nat (length bs)) BV2 ltac:(lia) HLN)
          as (cb & rest & EC & LN & R1 & R2 & R3).
        rewrite Nat2Z.id in R2, R3.
        assert (LC : zlength content = Z.of_nat (length cb)) by (rewrite EC; unfold zlength; rewrite length_map; reflexivity).
        rewrite <- LC in R2, R3.
        pose proof (blk_io RNG (psa_m s) _ m2 p A cap (A + zlength content) (Z.of_nat (length bs)) HP2 (or_introl eq_refl)
                      ltac:(lia) ltac:(lia) ltac:(lia)) as (DZ & DW & DR & DS & _).
        pose proof (stg_io RNG (psa_m s) _ m2 (Z.of_nat (length bs)) MR2 HN) as (SZ & SW & SR & SS).
        eapply (mn_memcpy_br AI L usp lo m1 RNG0 st1 LB1 HUSP HRSTK HRIMG H1_heap H1_rt RNG (psa_m s) _ m2 p A cap
                  (A + zlength content) A_READ_STAGE (length bs) bs (firstn (length bs) rest));
          [exact MR2| left; reflexivity| exact BR| lia| lia| lia| exact BA| reflexivity| ul| left; ul
          | right; unfold A_READ_STAGE; lia| exact R2| exact SZ| exact DZ| exact SW| exact DW| exact SR| exact DR
          | exact SS| exact DS|].
        intros m3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 MR3 RWB MU WM.
        replace (ret_pc (wz A_MN_MC1_RA)) with (wz A_MN_MC1_RA)
          by (symmetry; apply ret_pc_even; unfold A_MN_MC1_RA; [lia| reflexivity]).
        assert (K1 : rw_cells psegs m3 A [CB (length cb) cb]).
        { eapply mc_keep; [exact MU| | | exact R1]; cbn [cells_size csize].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_sub; [exact (proj1 BR)| lia| lia].
          - left. lia. }
        assert (K3 : rw_cells psegs m3 (A + zlength content + Z.of_nat (length bs))
                       [CB (length rest - length bs) (skipn (length bs) rest)]).
        { eapply mc_keep; [exact MU| | | exact R3]; cbn [cells_size csize].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_sub; [exact (proj1 BR)| lia| lia].
          - right. lia. }
        assert (BV3 : rd_binv m3 A cap (content ++ Driver.u8s_of_bytes bs)).
        { unfold Driver.u8s_of_bytes. rewrite EC.
          rewrite LC in RWB, K3.
          apply (binv_join_copy m3 A cap cb rest bs LN); [lia| exact K1| exact RWB| exact K3]. }
        assert (ZL2 : zlength (content ++ Driver.u8s_of_bytes bs) = zlength content + Z.of_nat (length bs))
          by (unfold zlength, Driver.u8s_of_bytes; rewrite length_app, length_map; lia).
        destruct (Z_lt_le_dec (zlength content + Z.of_nat (length bs)) cap) as [LT|GE].
        * eapply (A_mn_r6r RNG _ usp gp (wz RATP_A) F fc A (zlength content) (Z.of_nat (length bs)) cap) with (s1 := wz 0);
            [lia| lia| exact LT| lia|].
          apply evtF_done. unfold mn_iter_post, mn_loop_inv. left.
          unfold mn_rd_at. cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content]. rewrite ZL2.
          do 19 eexists. split; [reflexivity|].
          split; [exact MR3|]. split; [exact BV3|]. split; [exact SO|]. split; [exact CAPS| lia].
        * eapply (A_mn_r6g RNG _ usp gp (wz RATP_A) F fc A (zlength content) (Z.of_nat (length bs)) cap);
            [lia| lia| lia| lia|].
          apply evtF_done. unfold mn_iter_post, mn_loop_inv. right.
          unfold mn_gr_at. cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content].
          do 18 eexists. split; [reflexivity|].
          split; [exact MR3|]. split; [exact BV3|]. split; [exact SO|]. split; [exact CAPS| rewrite ZL2; lia].
  Qed.

  (** an iteration from READ: the grow test does not grow *)
  Lemma mn_iter_R : forall st s RNG ms, mn_rd_at st s RNG ms -> implMDA RNG (mn_body st) s mn_iter_post ms.
  Proof.
    intros [p cap content] s RNG ms H.
    pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HLT).
    cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content] in HLT.
    rewrite mn_body_eq. apply implMDA_bindK. unfold rl_g. cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content].
    replace (zlength content =? cap) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. apply evtF_done. cbv beta.
    apply mn_read_part. exact H.
  Qed.

  (** an iteration from GROW: too big (fprintf, exit(2)), or malloc(2 cap), memcpy(new, old, cap), free(old) and the
      read part *)
  Lemma mn_iter_G : forall st s RNG ms, mn_gr_at st s RNG ms -> implMDA RNG (mn_body st) s mn_iter_post ms.
  Proof.
    intros [p cap content] s RNG ms (A & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m
                                      & -> & MR & BV & SO & CAPS & HEQ).
    cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content] in *.
    pose proof (mn_caps_bound cap CAPS) as CBD.
    pose proof (mrc_blk RNG (psa_m s) _ m p A cap MR (or_introl eq_refl)) as BR.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_lin _ _ (proj1 BR)) as BL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BL.
    pose proof (@ATOP_hi rc) as AH. pose proof usp_seg as USPh.
    destruct (mrc_got RNG (psa_m s) _ m MR) as [G1 G2].
    pose proof MR as (_ & _ & _ & _ & _ & _ & _ & _ & FP).
    rewrite mn_body_eq. apply implMDA_bindK. unfold rl_g. cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content].
    replace (zlength content =? cap) with true by (symmetry; apply Z.eqb_eq; exact HEQ). cbv iota.
    destruct (Z.leb_spec Driver.MAX_INPUT cap) as [BIG|SMALL]; cbv iota.
    - (* too big: cap = 2^26 *)
      assert (EC : cap = 2 ^ 26) by (unfold Driver.MAX_INPUT in BIG; lia). rewrite EC in *.
      apply mpre. eapply (A_mn_r7t RNG _ usp gp (wz RATP_A) F fc). intros a0'.
      eapply (A_mn_ebig RNG _ usp gp (wz RATP_A) F fc); [exact G1| exact G2|
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]|].
      apply evtF_done. cbv beta.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
      + eapply (mn_diag_br AI exit_kitA L usp lo m1 RNG0 st1 LB1 so0 HUSP HRSTK HRSTKS HRIMG HRIMGS ACI_ERRNO ACI_EFILE
                  ACI_FILE ACI_BUF H1_heap H1_rt H1_stderr H1_stdout H1_exit EK AFPR canary ACI_SSP H1_ssp ACI_R H1_cli
                  Driver.DTooBig RNG s _ m);
          [exact MR| exact SO| split; reflexivity| exact HFRM].
      + intros u s' RNG' ms' ET. cbv beta. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
        eapply evtF_mono; [exact (mn_etail_exit exit_kitA usp lo HUSP s' RNG' ms' ET)|].
        intros ms'' PO. cbv beta. unfold rl_k. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
        apply evtF_done. exact PO.
    - (* the grow *)
      assert (CL : cap < 2 ^ 26) by (unfold Driver.MAX_INPUT in SMALL; lia).
      replace (cap * 2) with (2 * cap) by lia.
      apply mpre. eapply (A_mn_r7m RNG _ usp gp (wz RATP_A) F fc cap); [lia|].
      apply evtF_done. cbv beta.
      apply implMDA_bindK.
      eapply (mn_malloc_br RESV AI L usp lo m1 RNG0 HUSP HRSTK HRTOP ACI_ERRNO aci_stage0 HRESV RNG s _ m (2 * cap) A_MN_M2_RA gp);
        [exact MR| lia| unfold A_MN_M2_RA; lia| reflexivity
        | unfold A_MN_M2_RA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; lia| exact UM2| exact UMZ|].
      intros p' A' junk s' RNG' m2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 MR2 SO2 FP2 BR2 JK RA2 PR2. cbv beta iota.
      pose proof MR2 as (HP2 & _ & _ & _ & _ & _ & _ & _ & _).
      assert (BV2 : rd_binv m2 A cap content) by (eapply binv_pres; [exact PR2| left; reflexivity| lia| lia| exact BV]).
      destruct BV2 as (cb & rest & EC & LN & RWO).
      pose proof (cb_len _ _ _ _ JK) as LJ.
      destruct (cb_split2 m2 A' (Z.to_nat (2 * cap)) (Z.to_nat cap) junk LJ ltac:(lia) JK) as [J1 J2].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_lin _ _ (proj1 BR2)) as BL2.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BL2.
      pose proof (mrc_blk RNG' (psa_m s') _ m2 p A cap MR2 (or_intror (or_introl eq_refl))) as BR1.
      pose proof (blk_io RNG' (psa_m s') _ m2 p' A' (2 * cap) A' (Z.of_nat (Z.to_nat cap)) HP2 (or_introl eq_refl)
                    ltac:(lia) ltac:(lia) ltac:(lia)) as (DZ & DW & DR & DS & _).
      pose proof (blk_io RNG' (psa_m s') _ m2 p A cap A (Z.of_nat (Z.to_nat cap)) HP2 (or_intror (or_introl eq_refl))
                    ltac:(lia) ltac:(lia) ltac:(lia)) as (SZ & SW & SR & SS & _).
      assert (DJ : A' + Z.of_nat (Z.to_nat cap) <= A \/ A + Z.of_nat (Z.to_nat cap) <= A').
      { assert (NEB : HB p' A' (2 * cap) <> HB p A cap) by (intros E; injection E; intros; lia).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                      (or_introl eq_refl) (or_intror (or_introl eq_refl)) NEB) as D.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D.
        lia. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.rw_cells_bytes_at' _ _ _ _ RWO) as BA.
      cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
      apply mpre.
      eapply (A_mn_r8 RNG' _ usp gp (wz RATP_A) F fc A A' cap); [lia| lia|].
      replace (wz cap) with (wz (Z.of_nat (Z.to_nat cap))) by (rewrite Z2Nat.id by lia; reflexivity).
      eapply (mn_memcpy_br AI L usp lo m1 RNG0 st1 LB1 HUSP HRSTK HRIMG H1_heap H1_rt RNG' (psa_m s') _ m2 p' A' (2 * cap)
                A' A (Z.to_nat cap) (cb ++ rest) (firstn (Z.to_nat cap) junk));
        [exact MR2| left; reflexivity| exact BR2| lia| lia| lia| exact BA| rewrite length_app; lia| lia
        | right; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_sub; [exact (proj1 BR1)| lia| lia]
        | exact DJ| exact J1| exact SZ| exact DZ| exact SW| exact DW| exact SR| exact DR| exact SS| exact DS|].
      intros m3 v0 v1 v2 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 MR3 RWB MU WM.
      rewrite (Z2Nat.id cap) by lia.
      replace (ret_pc (wz A_MN_MC2_RA)) with (wz A_MN_MC2_RA)
        by (symmetry; apply ret_pc_even; unfold A_MN_MC2_RA; [lia| reflexivity]).
      assert (J2' : rw_cells psegs m3 (A' + cap) [CB (Z.to_nat cap) (skipn (Z.to_nat cap) junk)]).
      { replace (Z.to_nat (2 * cap) - Z.to_nat cap)%nat with (Z.to_nat cap) in J2 by lia.
        replace (A' + Z.of_nat (Z.to_nat cap)) with (A' + cap) in J2 by lia.
        eapply mc_keep; [exact MU| | | exact J2]; cbn [cells_size csize].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_sub; [exact (proj1 BR2)| lia| lia].
        - right. lia. }
      assert (BV3 : rd_binv m3 A' (2 * cap) content).
      { rewrite EC. apply (binv_join_grow m3 A' cap cb rest (skipn (Z.to_nat cap) junk));
          [lia| exact LN| rewrite length_skipn; lia| exact RWB| exact J2']. }
      pose proof MR3 as (HP3 & MI3 & ST3 & _ & _ & _ & _ & _ & FP3).
      eapply (A_mn_r9 RNG' _ usp gp (wz RATP_A) F fc A).
      apply evtF_done. cbv beta.
      apply implMDA_bindK.
      eapply (mn_free_br AI L usp lo RNG0 HUSP HRSTK HRTOP RNG' s' _ m3 p A cap A_MN_READ 2 gp);
        [exact HP3| exact MI3| exact ST3| exact FP3| right; left; reflexivity| unfold A_MN_READ; lia| reflexivity
        | unfold A_MN_READ, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; lia| lia| exact UFR| exact UFZ|].
      intros st' RNG'' m4 w0 w1 w2 d0 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 HP4 MI4 ST4 FP4 PR4. cbv beta.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. apply evtF_done. cbv beta.
      apply mn_read_part.
      assert (ND : List.NoDup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids (HB p' A' (2 * cap) :: HB p A cap :: LF)))
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP3).
      pose proof (mrc_heap_keep AI L usp lo m1 RNG0 HUSP ACI_ERRNO aci_stage0 RNG' RNG'' (psa_m s') st' _ _ _ m3 m4
                    MR3 FP4 HP4 MI4 ST4 PR4) as MR4.
      rewrite (lb_remove_grow p p' A A' cap (2 * cap) LF ND) in MR4, PR4.
      unfold mn_rd_at. cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content]. rewrite HEQ.
      do 19 eexists. split; [reflexivity|].
      split; [exact MR4|].
      split; [eapply binv_pres; [exact PR4| left; reflexivity| lia| lia| exact BV3]|].
      split; [change (psa_so (set_ma st' s')) with (psa_so s'); rewrite SO2; exact SO|].
      split; [apply mn_caps_dbl; [exact CAPS| exact CL]| lia].
  Qed.

  Lemma mn_iter : forall st s RNG ms, mn_loop_inv st s RNG ms -> implMDA RNG (mn_body st) s mn_iter_post ms.
  Proof. intros st s RNG ms [H|H]; [apply mn_iter_R| apply mn_iter_G]; exact H. Qed.

  (** THE LOOP: any fuel *)
  Lemma mn_loop : forall fuel st s RNG ms, mn_loop_inv st s RNG ms ->
    implMDA RNG (mloop fuel mn_body st) s mn_loop_post ms.
  Proof.
    induction fuel as [|fuel IH]; intros st s RNG ms H.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_unr.
    - cbn [mloop]. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind; [exact (mn_iter st s RNG ms H)|].
      intros [st'|v] s' RNG' ms' H'; cbv beta iota; cbn [mn_iter_post] in H'.
      + apply IH. exact H'.
      + apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. apply evtF_done. exact H'.
  Qed.
End MnLoop.
