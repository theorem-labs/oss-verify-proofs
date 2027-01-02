(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody SysStateFacts DslZlibS ZHooksS StrError GzErrorS GzReadM
  GzReadFacts GzReadRun GzBoundS GzRunFacts GzPathS GzStrErrCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC GzReadP GzReadPW2 GzZrC0 GzZrC1
  GzKeepSeqP GzRocDS AddrPS GzWriteDS TrampSysStmt TrampSysStmtS ZliftSKitP GzStrKeptRoP GzRheapRoP GzReadFrameP
  GzDpostSeqP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadSegP GzReadSegGP GzReadBridgeP GzReadLoopInvP
  GzReadLoopInv1bP GzLoadKitP GzReadCopyDSegP GzReadErrStepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzPutRunPf.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
Lemma sys_read_errno : forall s e fd n bn, let '(_, e', _, _) := SysState.sys_read s e fd n bn in
  e' = e \/ e' = SysState.EBADF \/ e' = SysState.EFAULT \/ e' = SysState.EINVAL \/ e' = SysState.EIO
  \/ e' = SysState.EINTR \/ e' = SysState.EAGAIN.
Proof.
  intros s e fd n bn. unfold SysState.sys_read.
  destruct (SysState.tick s SysState.K_READ) as [en s0].
  destruct (SysState.desc_of s0 fd) as [dd|]; [| tauto].
  cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; tauto.
Qed.

Lemma sys_read_erange : forall s e fd n bn, 0 <= e < 2^31 ->
  let '(_, e', _, _) := SysState.sys_read s e fd n bn in 0 <= e' < 2^31.
Proof.
  intros s e fd n bn H. pose proof (sys_read_errno s e fd n bn) as H0.
  destruct (SysState.sys_read s e fd n bn) as [[[r e'] bs] s'].
  unfold SysState.EBADF, SysState.EFAULT, SysState.EINVAL, SysState.EIO, SysState.EINTR, SysState.EAGAIN in H0. lia.
Qed.

 
Ltac clear_nonarith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with
             | Prop =>
                 lazymatch T with
                 | _ <= _ => fail | _ < _ => fail | @eq Z _ _ => fail | _ /\ _ => fail | ~ _ => fail | _ \/ _ => fail
                 | _ => clear H
                 end
             end
         end.
Ltac liaq := clear_nonarith; lia.

 
Lemma sys_read_neg : forall s e fd n bn, 0 <= n -> fst (fst (fst (SysState.sys_read s e fd n bn))) < 0 ->
  fst (fst (fst (SysState.sys_read s e fd n bn))) = -1.
Proof.
  intros s e fd n bn N0. unfold SysState.sys_read. destruct (SysState.tick s SysState.K_READ) as [en s1].
  destruct (SysState.desc_of s1 fd) as [dd|]; [| intros _; reflexivity].
  cbv zeta.
  repeat match goal with
         | |- context [if ?c then _ else _] =>
             lazymatch c with context [if _ then _ else _] => fail | _ => let E := fresh "E" in destruct c eqn:E end
         end;
  cbn [fst snd]; intros HX; try reflexivity; exfalso;
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ >? _) = true |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_lt in H
  | H : (_ >? _) = false |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_ge in H
  | H : (_ >=? _) = true |- _ => rewrite Z.geb_leb in H; apply Z.leb_le in H
  | H : (_ >=? _) = false |- _ => rewrite Z.geb_leb in H; apply Z.leb_gt in H
  | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
  end;
  try match type of HX with context [SysState.short_count ?a ?b] =>
        pose proof (SysStateBody.short_count_range a b ltac:(lia)) end;
  unfold SysState.MAX_RW_COUNT in *; lia.
Qed.

 
Lemma strerr_len : forall e, Z.of_nat (length (StrError.strerror_m e)) <= 40.
Proof.
  assert (H : forallb (fun s => Nat.leb (length (StrError.bytes_of_string s)) 40) StrError.errmsg_strings = true)
    by (vm_compute; reflexivity).
  intros e. unfold StrError.strerror_m. rewrite forallb_forall in H.
  destruct (Nat.lt_ge_cases (Z.to_nat (StrError.strerror_idx e)) (length StrError.errmsg_strings)) as [LT|GE].
  - pose proof (H _ (nth_In _ String.EmptyString LT)) as H1. apply Nat.leb_le in H1. lia.
  - rewrite nth_overflow by exact GE. simpl. lia.
Qed.

 
Lemma sys_read_errc : forall s e fd n bn, 0 <= n -> fst (fst (fst (SysState.sys_read s e fd n bn))) < 0 ->
  0 < snd (fst (fst (SysState.sys_read s e fd n bn))) < 4096.
Proof.
  intros s e fd n bn N0. unfold SysState.sys_read. destruct (SysState.tick s SysState.K_READ) as [en s1].
  destruct (SysState.desc_of s1 fd) as [dd|];
    [| intros _; cbn [fst snd]; unfold SysState.EBADF; lia].
  cbv zeta.
  repeat match goal with
         | |- context [if ?c then _ else _] =>
             lazymatch c with context [if _ then _ else _] => fail | _ => let E := fresh "E" in destruct c eqn:E end
         end;
  cbn [fst snd]; intros HX;
  unfold SysState.EBADF, SysState.EFAULT, SysState.EINVAL, SysState.EIO, SysState.EINTR, SysState.EAGAIN;
  try lia; exfalso;
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ >? _) = true |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_lt in H
  | H : (_ >? _) = false |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_ge in H
  | H : (_ >=? _) = true |- _ => rewrite Z.geb_leb in H; apply Z.leb_le in H
  | H : (_ >=? _) = false |- _ => rewrite Z.geb_leb in H; apply Z.leb_gt in H
  | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
  end;
  try match type of HX with context [SysState.short_count ?a ?b] =>
        pose proof (SysStateBody.short_count_range a b ltac:(lia)) end;
  unfold SysState.MAX_RW_COUNT in *; lia.
Qed.

Lemma load_run_errc : forall (fuel : nat) fd len acc s e r bs s' e',
  GzLoadKitP.load_run fuel fd len acc s e = (r, bs, s', e') -> Z.of_nat (length acc) <= len -> r < 0 -> 0 < e' < 4096.
Proof.
  induction fuel as [|f IH]; intros fd len acc s e r bs s' e' H HL HR.
  - cbn in H. inversion H; subst. lia.
  - cbn [GzLoadKitP.load_run] in H.
    pose proof (sys_read_errc s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false
                  ltac:(unfold GzReadM.GZ_LOAD_MAX; lia)) as NG.
    pose proof (GzReadFacts.sys_read_len s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false
                  ltac:(unfold GzReadM.GZ_LOAD_MAX; lia)) as LN.
    destruct (SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false)
      as [[[r1 e1] bs1] s1].
    cbn [fst snd] in NG, LN.
    destruct (r1 <=? 0).
    + inversion H; subst. exact (NG HR).
    + destruct (Z.of_nat (length acc) + r1 <? len) eqn:E.
      * apply Z.ltb_lt in E. apply (IH fd len (acc ++ bs1) s1 e1 r bs s' e' H); [| exact HR].
        rewrite length_app, Nat2Z.inj_add. lia.
      * inversion H; subst. exact (NG HR).
Qed.

 
Lemma load_run_neg : forall (fuel : nat) fd len acc s e r bs s' e',
  GzLoadKitP.load_run fuel fd len acc s e = (r, bs, s', e') -> Z.of_nat (length acc) <= len -> r < 0 -> r = -1.
Proof.
  induction fuel as [|f IH]; intros fd len acc s e r bs s' e' H HL HR.
  - cbn in H. inversion H; subst. lia.
  - cbn [GzLoadKitP.load_run] in H.
    pose proof (sys_read_neg s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false
                  ltac:(unfold GzReadM.GZ_LOAD_MAX; lia)) as NG.
    pose proof (GzReadFacts.sys_read_len s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false
                  ltac:(unfold GzReadM.GZ_LOAD_MAX; lia)) as LN.
    destruct (SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false)
      as [[[r1 e1] bs1] s1].
    cbn [fst snd] in NG, LN.
    destruct (r1 <=? 0).
    + inversion H; subst. exact (NG HR).
    + destruct (Z.of_nat (length acc) + r1 <? len) eqn:E.
      * apply Z.ltb_lt in E. apply (IH fd len (acc ++ bs1) s1 e1 r bs s' e' H); [| exact HR].
        rewrite length_app, Nat2Z.inj_add. lia.
      * inversion H; subst. exact (NG HR).
Qed.

Lemma eof_noop : forall g a, gz_eof g = 0 -> gz_set_eof 0 (gz_set_again a g) = gz_set_again a g.
Proof. intros g a E. destruct g. cbn in E |- *. subst. reflexivity. Qed.

Lemma again_eof_swap : forall g, gz_eof g = 0 -> gz_set_again 1 (gz_set_again 0 g) = gz_set_eof 0 (gz_set_again 1 g).
Proof. intros g E. destruct g. cbn in E |- *. subst. reflexivity. Qed.

 
Lemma sys_read_size : forall s e fd n bn, SysState.s_size (snd (SysState.sys_read s e fd n bn)) = SysState.s_size s.
Proof.
  intros s e fd n bn. unfold SysState.sys_read, SysState.tick. cbv zeta.
  destruct (SysState.desc_of _ fd) as [dd|]; [| reflexivity].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma sys_read_none : forall s e fd n bn, SysState.desc_of s fd = None ->
  SysState.desc_of (snd (SysState.sys_read s e fd n bn)) fd = None.
Proof.
  intros s e fd n bn H. pose proof (SysStateFacts.desc_of_ticked s SysState.K_READ fd) as T.
  unfold SysStateFacts.ticked in T. unfold SysState.sys_read.
  destruct (SysState.tick s SysState.K_READ) as [en s0]. cbn [snd] in T. rewrite T, H. cbn [snd]. rewrite T. exact H.
Qed.

 
Lemma load_run_keep : forall (fuel : nat) fd len acc s e r bs s' e',
  GzLoadKitP.load_run fuel fd len acc s e = (r, bs, s', e') -> Z.of_nat (length acc) <= len ->
  SysState.s_size s' = SysState.s_size s /\ (SysState.desc_of s fd = None -> SysState.desc_of s' fd = None)
  /\ (SysState.sys_wf s -> SysState.sys_wf s').
Proof.
  induction fuel as [|f IH]; intros fd len acc s e r bs s' e' H HL.
  - cbn in H. inversion H; subst. auto.
  - cbn [GzLoadKitP.load_run] in H.
    pose proof (sys_read_size s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false) as SZ.
    pose proof (sys_read_none s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false) as NO.
    pose proof (GzReadFacts.sys_read_len s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false
                  ltac:(unfold GzReadM.GZ_LOAD_MAX; lia)) as LN.
    pose proof (SysStateBody.sys_read_wf s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false) as WF.
    destruct (SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false)
      as [[[r1 e1] bs1] s1].
    cbn [fst snd] in SZ, NO, LN, WF.
    destruct (r1 <=? 0).
    + inversion H; subst. split; [exact SZ|]. split; [exact NO|]. intros W. apply WF; [exact W| unfold GzReadM.GZ_LOAD_MAX; lia].
    + destruct (Z.of_nat (length acc) + r1 <? len) eqn:E.
      * apply Z.ltb_lt in E.
        destruct (IH fd len (acc ++ bs1) s1 e1 r bs s' e' H) as (A1 & A2 & A3).
        { rewrite length_app, Nat2Z.inj_add. lia. }
        split; [rewrite A1; exact SZ|]. split; [intros Hn; exact (A2 (NO Hn))|].
        intros W. apply A3. apply WF; [exact W| unfold GzReadM.GZ_LOAD_MAX; lia].
      * inversion H; subst. split; [exact SZ|]. split; [exact NO|].
        intros W. apply WF; [exact W| unfold GzReadM.GZ_LOAD_MAX; lia].
Qed.

Lemma wmono_tr : forall segs m1 m2 m3, Frame.wmono segs m1 m2 -> Frame.wmono segs m2 m3 -> Frame.wmono segs m1 m3.
Proof. intros segs m1 m2 m3 W1 W2 x H. exact (W2 x (W1 x H)). Qed.

 
Lemma cb_merge2 : forall m A (k1 k2 : nat) x y, rw_cells DPSImg.psegsS m A [CB k1 x; CB k2 y] ->
  rw_cells DPSImg.psegsS m A [CB (k1 + k2) (x ++ y)].
Proof.
  intros m A k1 k2 x y H. pose proof H as [[Hwf _] _].
  cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (W1 & W2 & _).
  apply (GzReadBridgeP.rw_cells_rebytes m A _ _ H).
  - cbn [cells_wf cell_wf]. rewrite length_app, W1, W2. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.

Lemma cb_merge_hd : forall m A (k1 k2 : nat) x y rest, rw_cells DPSImg.psegsS m A (CB k1 x :: CB k2 y :: rest) ->
  rw_cells DPSImg.psegsS m A (CB (k1 + k2) (x ++ y) :: rest).
Proof.
  intros m A k1 k2 x y rest H. pose proof H as [[Hwf _] _].
  cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (W1 & W2 & W3).
  apply (GzReadBridgeP.rw_cells_rebytes m A _ _ H).
  - cbn [cells_wf cell_wf]. rewrite length_app, W1, W2. split; [reflexivity| exact W3].
  - cbn [cells_bytes cbytes]. rewrite app_assoc. reflexivity.
Qed.

Lemma rdl_small : forall n, 0 <= n <= 32768 -> TrampSysStmt.read_dst_len n = n.
Proof.
  intros n H. unfold TrampSysStmt.read_dst_len, SysState.SSIZE_MAX, SysState.zmin, SysState.MAX_RW_COUNT.
  destruct (n >? _) eqn:E; [apply Z.gtb_lt in E; lia|]. destruct (n <? _) eqn:E2; [reflexivity|].
  apply Z.ltb_ge in E2. lia.
Qed.

 
Definition w8at (bs : list byte) (k : nat) : Z := bv_unsigned (le_bytes_to_word (firstn 8 (skipn k bs))).

Lemma w8at_le8 : forall bs k, (k + 8 <= length bs)%nat -> le8 (Z_to_bv 64 (w8at bs k)) = firstn 8 (skipn k bs).
Proof.
  intros bs k L. unfold w8at. rewrite Z_to_bv_bv_unsigned.
  apply GzDpostSeqP.gzpn_le8_inv. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma zs_cur_head : forall (m : mem) (a ni ai no ao : Z) (zr1 zr2 : list byte),
  length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells DPSImg.psegsS m a (GzReadBridgeP.zs_cur ni ai no ao zr1 zr2) ->
  rw_cells DPSImg.psegsS m a (GzReadSegP.zs_head ni ai (w8at zr1 4) no ao (w8at zr2 4) (firstn 4 zr1) (firstn 4 zr2)).
Proof.
  intros m a ni ai no ao zr1 zr2 L1 L2 H.
  assert (E1 : zr1 = firstn 4 zr1 ++ firstn 8 (skipn 4 zr1)).
  { rewrite <- (firstn_skipn 4 zr1) at 1. f_equal. rewrite firstn_all2; [reflexivity|].
    rewrite length_skipn. lia. }
  assert (E2 : zr2 = firstn 4 zr2 ++ firstn 8 (skipn 4 zr2) ++ skipn 12 zr2).
  { rewrite <- (firstn_skipn 4 zr2) at 1. f_equal.
    rewrite <- (firstn_skipn 8 (skipn 4 zr2)) at 1. f_equal. rewrite skipn_skipn. reflexivity. }
  assert (H' : rw_cells DPSImg.psegsS m a
                 (GzReadSegP.zs_head ni ai (w8at zr1 4) no ao (w8at zr2 4) (firstn 4 zr1) (firstn 4 zr2)
                  ++ [CB 64 (skipn 12 zr2)])).
  { eapply GzReadBridgeP.rw_cells_rebytes; [exact H| |].
    - cbn [GzReadSegP.zs_head app cells_wf cell_wf]. rewrite !length_firstn, length_skipn, L1, L2.
      repeat split; reflexivity.
    - unfold GzReadSegP.zs_head, GzReadBridgeP.zs_cur, GzStateP.c4, GzStateP.c8.
      cbn [app cells_bytes cbytes].
      rewrite !w8at_le8 by lia.
      rewrite E1 at 3. rewrite E2 at 4. rewrite ?app_nil_r, <- ?app_assoc. reflexivity. }
  apply GzReadBridgeP.rw_cells_split2 in H'. exact (proj1 H').
Qed.

 
Lemma sys_cells_keep : forall m m' s, TrampSysStmt.sys_cells DPSImg.psegsS AddrPS.d_fabsent m s ->
  Frame.wmono DPSImg.psegsS m m' ->
  (forall a, TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent -> m' (wa a) = m (wa a)) ->
  TrampSysStmt.sys_cells DPSImg.psegsS AddrPS.d_fabsent m' s.
Proof.
  intros m m' s H W E.
  refine (SysCellsP.sys_cells_magree DPSImg.psegsS AddrPS.d_fabsent
            (fun a => TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= a < TrampSysStmt.SYS_END AddrPS.d_fabsent) m m' s _ (fun a Ha => Ha) H).
  intros a _ Ha. split; [exact (E a Ha)|]. intros Hv. exact (W _ Hv).
Qed.

Lemma stk_keep : forall segs m m' lo hi, Frame.stk segs m lo hi ->
  (forall a, lo <= a < hi -> m' (wa a) = m (wa a)) -> Frame.stk segs m' lo hi.
Proof.
  intros segs m m' lo hi (A0 & A1 & A2) E. split; [exact A0|]. split; [exact A1|].
  intros a Ha. unfold wview, mrd. rewrite (E a Ha). exact (A2 a Ha).
Qed.

Lemma rw_cells_cb0 : forall m A cs, rw_cells DPSImg.psegsS m A cs -> rw_cells DPSImg.psegsS m A (CB 0 [] :: cs).
Proof.
  intros m A cs H. pose proof H as [[Hwf _] _].
  apply (GzReadBridgeP.rw_cells_rebytes m A _ _ H); [cbn [cells_wf cell_wf]; split; [reflexivity| exact Hwf]|].
  reflexivity.
Qed.

 
Lemma ivl_apart : forall a n lo2 hi2, 0 < n -> lo2 < hi2 -> (forall x, a <= x < a + n -> ~ (lo2 <= x < hi2)) ->
  a + n <= lo2 \/ hi2 <= a.
Proof.
  intros a n lo2 hi2 Hn Hl H. destruct (Z_le_gt_dec (a + n) lo2) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec hi2 a) as [L2|L2]; [right; exact L2|].
  exfalso. apply (H (Z.max a lo2)); lia.
Qed.

 
Definition mixm (f : Z -> bool) (m' m : mem) : mem := fun x => if f (bv_unsigned x) then m' x else m x.

Lemma mixm_wview : forall segs f m' m x,
  wview segs (mixm f m' m) x = if f (bv_unsigned x) then wview segs m' x else wview segs m x.
Proof. intros segs f m' m x. unfold wview, mixm. destruct (f (bv_unsigned x)); reflexivity. Qed.

Lemma mixm_mrd : forall segs f m' m x,
  mrd segs (mixm f m' m) x = if f (bv_unsigned x) then mrd segs m' x else mrd segs m x.
Proof. intros segs f m' m x. unfold mrd, mixm. destruct (f (bv_unsigned x)); reflexivity. Qed.

Lemma mixm_mem_inv : forall segs f m' m, mem_inv segs m' -> mem_inv segs m -> mem_inv segs (mixm f m' m).
Proof.
  intros segs f m' m H1 H2 a b0 E. unfold mixm in E. destruct (f (bv_unsigned a)); [exact (H1 a b0 E)| exact (H2 a b0 E)].
Qed.

Lemma mixm_wmono_l : forall segs f m' m, Frame.wmono segs m m' -> Frame.wmono segs m (mixm f m' m).
Proof.
  intros segs f m' m W x H. rewrite mixm_wview. destruct (f (bv_unsigned x)); [exact (W x H)| exact H].
Qed.

Lemma mixm_wmono_r : forall segs f m' m, Frame.wmono segs m m' -> Frame.wmono segs (mixm f m' m) m'.
Proof.
  intros segs f m' m W x H. rewrite mixm_wview in H. destruct (f (bv_unsigned x)); [exact H| exact (W x H)].
Qed.

Lemma mixm_stk : forall segs f m' m lo hi, Frame.stk segs m' lo hi -> Frame.stk segs m lo hi ->
  Frame.stk segs (mixm f m' m) lo hi.
Proof.
  intros segs f m' m lo hi (A0 & A1 & A2) (_ & _ & B2). split; [exact A0|]. split; [exact A1|].
  intros a Ha. rewrite mixm_wview, mixm_mrd. destruct (f (bv_unsigned (wa a))); [exact (A2 a Ha)| exact (B2 a Ha)].
Qed.

Lemma mixm_in : forall f m' m x, f (bv_unsigned x) = true -> mixm f m' m x = m' x.
Proof. intros f m' m x E. unfold mixm. rewrite E. reflexivity. Qed.

Lemma mixm_out : forall f m' m x, f (bv_unsigned x) = false -> mixm f m' m x = m x.
Proof. intros f m' m x E. unfold mixm. rewrite E. reflexivity. Qed.

 
Lemma rw_cells_local : forall segs m m' A cs, rw_cells segs m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a)) -> rw_cells segs m' A cs.
Proof.
  intros segs m m' A cs [[Hwf (H0 & H1 & Hb)] (W0 & W1 & Hw)] E.
  pose proof (cells_bytes_length cs Hwf) as LB.
  split; [split; [exact Hwf| split; [exact H0| split; [exact H1|]]]|].
  - intros i Hi. rewrite <- (Hb i Hi). unfold mrd. rewrite (E (A + Z.of_nat i)) by (rewrite LB in Hi; lia). reflexivity.
  - split; [exact W0| split; [exact W1|]]. intros i Hi. unfold wview. rewrite (E (A + i)) by lia. exact (Hw i Hi).
Qed.

 
Section CopyD.
  Context {rc : runConstT}.
  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat).
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -112)).
  #[local] Abbreviation INVK :=(@GzReadLoopInvP.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                               s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation RHND := (GzReadLoopInvP.RHND LB p).
   
  Hypothesis H_ENTRY : GzReadLoopInvP.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
   
  Hypothesis H_CALLEE : @GzReadLoopInvP.INV_CALLEE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_STORE : @GzReadLoopInvP.INV_STORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_BSTORE : @GzReadLoopInvP.INV_BSTORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
   
  Hypothesis H_READ : TrampSysStmtS.tramp_sys_read_stmtS.
  Hypothesis H_STRERR : @GzStrErrCalleeS.strerror_gz_spec_S_stmt rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B
                          GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep
                          GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
                          AddrPS.f_strerror.
   
  Hypothesis H_GZERR : @GzReadErrStepP.GZERR_HYP rc.
  Hypothesis H_BAPART : @GzReadLoopInvP.BAPART_CALLEE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_BUFKEEP : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst)
      (m' : mem) (st' : PState) (d' : DS) (LBL' : list block) (fc' : bv 32) (Wc : Z -> Prop),
    INVK m st d LBL fc g -> RHND m d LBL g -> GzReadLoopInvP.BAPART p b len d LBL g ->
    (forall a, Wc a -> gzfp (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL) p g a) ->
    GzZrC1.ZCPOSTC spk tp LB LBL Wc lo m st' d' m' LBL' fc' B ->
    DrvAgree.magree GzCallConcP.gzc_psegs (GzReadP.in_buf b len) m m'.

   
  Definition dsx (d : DS) (s' : SysState.sysS) (e' : Z) : DS :=
    ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' []) d.

  

  Lemma tsys_post : forall (mB mF : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (s' : SysState.sysS)
      (e' : Z),
    GzZrC0.ZCPRE 0 0 mB st d LB LBL (Z_to_bv 64 0) spk tp fc lo B ->
    Frame.wmono GzCallConcP.gzc_psegs mB mF -> mem_inv GzCallConcP.gzc_psegs mF ->
    Frame.stk GzCallConcP.gzc_psegs mF lo (bv_unsigned spk) ->
    (forall x : word, ~ (lo <= bv_unsigned x < bv_unsigned spk) ->
       ~ GzCallP.gz_tsys GzCallConcP.gzc_SYS_B tp (bv_unsigned x) -> mF x = mB x) ->
    TrampSysStmt.sys_cells GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B mF s' ->
    rw_cells GzCallConcP.gzc_psegs mF (errno_addr tp) [C4 (Z_to_bv 64 e')] ->
    GzZrC1.ZCPOSTC spk tp LB LBL (fun _ => False) lo mB st (dsx d s' e') mF LBL fc B.
  Proof using.
    intros mB mF st d LBL fc s' e' [DP XP] W MI STK CH SC EC.
    destruct DP as (RH & LR & ND & RA & SPB & SYS & ERR & SCH & AT & BRK).
    destruct XP as (TP & SPA & RAA & FRM & B47 & PRE & LOC & S32 & AN & ANT & CFG & IDS).
    destruct SYS as (_ & _ & LOS & _ & _ & _).
    assert (TB : forall a, GzCallP.gz_tsys GzCallConcP.gzc_SYS_B tp a -> a < ATOP).
    { intros a Ha. rewrite TP in Ha. exact (GzCallConcP.gzc_tsys_below a Ha). }
    split; [| split; [split; [exact FRM| exact BRK]| split; [exact ND| exact IDS]]].
    split; [exact MI|]. split; [exact STK|]. split.
    { refine (GzCallConcP.gzc_rauxv_tsys st (LB ++ LBL) mB mF B RA RH W _).
      intros x [(H1 & _ & H3)| H1]; apply CH.
      - lia.
      - rewrite TP. exact H3.
      - lia.
      - intros T. pose proof (TB _ T). lia. }
    split.
    { refine (GzCallConcP.gzc_rheap_tsys st (LB ++ LBL) mB mF RH W _).
      intros x H1 _ H3. apply CH; [lia|]. rewrite TP. exact H3. }
    split; [exact LR|]. split.
    { refine (GzCallConcP.gzc_rpres_x (LB ++ LBL) lo (bv_unsigned spk) _ mB mF AT _ W _).
      - intros k Hk. exact (proj2 (proj2 (GzCallConcP.gzc_rheap_below st _ mB k RH Hk))).
      - intros x H1 H2. apply CH; [exact H1|]. intros T. apply H2. right.
        destruct T as [T| T]; [left; exact T| right; left; exact T]. }
    split; [exact SC|]. split; [exact EC|]. split.
    { refine (GzCallConcP.gzc_sched_dstate mF d _ (GzCallConcP.gzc_sched_frame mB mF d SCH W _) eq_refl eq_refl eq_refl).
      intros x Hx. apply CH.
      - pose proof (GzCallConcP.gzc_sched_below _ Hx). lia.
      - rewrite TP. exact (GzCallConcP.gzc_sched_apart_tsys _ Hx). }
    intros k Hk. left. exact Hk.
  Qed.

  #[local] Abbreviation PS := GzCallConcP.gzc_psegs.
  #[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
  #[local] Abbreviation BAPART := (GzReadLoopInvP.BAPART p b len).
  #[local] Abbreviation inv_pre := (@GzReadLoopInv1bP.rl1_inv_pre rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation inv_tick := (@GzReadLoopInv1bP.rl1_inv_tick rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation inv_mem := (@GzReadLoopInv1bP.rl1_inv_mem rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation inv_ticks := (@GzReadLoopInv1bP.rl1_inv_ticks rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).

   
  Definition fS (z : Z) : bool := (p <=? z) && (z <? p + 248).
  Definition fW (lo' hi' z : Z) : bool := (lo' <=? z) && (z <? hi').

  Lemma spk_val : bv_unsigned spk = bv_unsigned sp + -112.
  Proof using H_ENTRY.
    destruct H_ENTRY as (Hp & Hplo & _ & Hlosp & Hsp & _).
    apply unsigned_lit. pose proof (bv_unsigned_in_range _ sp). lia.
  Qed.

   
  Lemma fp_apart : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (g : gzst) (a : Z),
    GzCallConcP.gzc_RHEAP st (LB ++ LBL) m -> ATOP <= lo -> RHND m d LBL g -> gzfp (Lof d LBL) p g a ->
    0 <= a < lo /\ ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp (Z_to_bv 64 GzCallConcP.gzc_RATP) a.
  Proof using.
    intros m st d LBL g a RH AT RHN Hfp.
    pose proof (GzReadLoopInv1bP.rl1_state_listed LB p m d LBL g RHN) as SL.
    pose proof (GzReadLoopInv1bP.rl1_fp_listed p d LBL g a SL Hfp) as FL.
    pose proof (GzReadLoopInv1bP.rl1_in_blks_app_l LB LBL a FL) as FL'.
    split.
    - destruct FL' as (k & Hk & Ha). destruct (GzCallConcP.gzc_rheap_below st _ m k RH Hk) as (H0 & H1 & H2). lia.
    - exact (GzCallConcP.gzc_heap_apart_xsys st _ m a RH FL').
  Qed.

  

  Lemma invk_turn_step : forall (m mF : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g g1 : gzst)
      (s' : SysState.sysS) (e' lo' hi' : Z),
    INVK m st d LBL fc g -> RHND m d LBL g -> BAPART d LBL g ->
    gz_self g1 = gz_self g -> gz_blks g1 = gz_blks g ->
    RHND (mixm fS mF m) d LBL g1 -> GzReadPW2.rd_f2s g1 (dsx d s' e') ->
    Frame.wmono PS m mF -> mem_inv PS mF -> Frame.stk PS mF lo (bv_unsigned spk) ->
    b <= lo' -> hi' <= b + len ->
    (forall x : word, fS (bv_unsigned x) = false -> fW lo' hi' (bv_unsigned x) = false ->
       ~ (lo <= bv_unsigned x < bv_unsigned spk) -> ~ GzCallP.gz_tsys GzCallConcP.gzc_SYS_B tp (bv_unsigned x) ->
       mF x = m x) ->
    TrampSysStmt.sys_cells PS GzCallConcP.gzc_SYS_B mF s' ->
    rw_cells PS mF (errno_addr tp) [C4 (Z_to_bv 64 e')] ->
    INVK mF st (dsx d s' e') LBL fc g1 /\ RHND mF (dsx d s' e') LBL g1 /\ BAPART (dsx d s' e') LBL g1.
  Proof using H_BSTORE H_CALLEE H_ENTRY H_STORE.
    intros m mF st d LBL fc g g1 s' e' lo' hi' INV RH BA ES EB RHA F2 WM MIF STKF Hlo' Hhi' CH SC EC.
    pose proof H_ENTRY as (Hp & Hplo & Himg & Hlosp & Hsp & Hlen & Hb & Hbe & BSt & BX & BLc & BC & BE & HF & HD1 & HD2 &
                           HD3 & HD4 & BSTK & HTK & HBB).
    pose proof spk_val as SV.
    destruct (inv_mem m st d LBL fc g INV) as (MI & RHP & LR & STK).
    assert (TK0 : DState.d_alloc_n d + 0 < 2^31).
    { apply (inv_tick m st d LBL fc g 0 INV HTK). unfold GzReadPW2.GZFETCH_TICKS_W. lia. }
    assert (PRE0 : GzZrC0.ZCPRE 0 0 m st d LB LBL (Z_to_bv 64 0) spk tp fc lo B).
    { apply (inv_pre m st d LBL fc g 0 0 (Z_to_bv 64 0) INV); [lia| unfold TrampSysStmt.READ_DEPTH in HD4; lia| lia|
        exact TK0| reflexivity]. }
    assert (AT : ATOP <= lo) by (destruct PRE0 as [DP _]; destruct DP as (_ & _ & _ & _ & _ & _ & _ & _ & AT & _); exact AT).
    assert (ETP : tp = Z_to_bv 64 GzCallConcP.gzc_RATP) by (destruct PRE0 as [_ XP]; exact (proj1 XP)).
    set (mA := mixm fS mF m).
    set (mB := mixm (fW lo' hi') mF mA).
    assert (WMA : Frame.wmono PS m mA) by exact (mixm_wmono_l PS fS mF m WM).
    assert (WAF : Frame.wmono PS mA mF) by exact (mixm_wmono_r PS fS mF m WM).
    assert (WMB : Frame.wmono PS mA mB) by exact (mixm_wmono_l PS (fW lo' hi') mF mA WAF).
    assert (WBF : Frame.wmono PS mB mF) by exact (mixm_wmono_r PS (fW lo' hi') mF mA WAF).
    assert (MIA : mem_inv PS mA) by exact (mixm_mem_inv PS fS mF m MIF MI).
    assert (MIB : mem_inv PS mB) by exact (mixm_mem_inv PS (fW lo' hi') mF mA MIF MIA).
    assert (STKA : Frame.stk PS mA lo (bv_unsigned spk)) by exact (mixm_stk PS fS mF m lo _ STKF STK).
    assert (STKB : Frame.stk PS mB lo (bv_unsigned spk)) by exact (mixm_stk PS (fW lo' hi') mF mA lo _ STKF STKA).
     
    assert (FPA : forall a, gzfp (Lof d LBL) p g1 a ->
              0 <= a < lo /\ ~ GzCallP.gz_tsys GzCallConcP.gzc_SYS_B tp a /\ fW lo' hi' a = false).
    { intros a Ha. pose proof (GzReadLoopInv1bP.rl1_gzfp_ext _ p g g1 a EB ES Ha) as Ha0.
      destruct (fp_apart m st d LBL g a RHP AT RH Ha0) as (R1 & R2).
      split; [exact R1|]. split.
      - intros T. apply R2. rewrite <- ETP. destruct T as [T| T]; [left; exact T| right; left; exact T].
      - unfold fW. destruct (lo' <=? a) eqn:E1; [| reflexivity]. destruct (a <? hi') eqn:E2; [| reflexivity].
        exfalso. apply Z.leb_le in E1. apply Z.ltb_lt in E2. apply (BA a); [unfold GzReadP.in_buf; lia| exact Ha0]. }
     
    assert (INVA : INVK mA st d LBL fc g1).
    { refine (H_STORE m mA st d LBL fc g g1 INV RH WMA MIA _ _ ES EB).
      - rewrite <- SV. exact STKA.
      - intros x Hx. apply mixm_out. unfold fS. destruct (p <=? bv_unsigned x) eqn:E1; [| reflexivity].
        destruct (bv_unsigned x <? p + 248) eqn:E2; [| reflexivity].
        exfalso. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia. }
     
    assert (INVB : INVK mB st d LBL fc g1).
    { refine (H_BSTORE mA mB st d LBL fc g1 lo' hi' INVA WMB MIB _ Hlo' Hhi' _).
      - rewrite <- SV. exact STKB.
      - intros x Hx. apply mixm_out. unfold fW. destruct (lo' <=? bv_unsigned x) eqn:E1; [| reflexivity].
        destruct (bv_unsigned x <? hi') eqn:E2; [| reflexivity].
        exfalso. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia. }
    destruct RHA as (REPA & IHA & RHA3).
     
    assert (REPB : GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC mB (Lof d LBL) p g1).
    { refine (GzStateP.gzrep_agree PS _ _ mA mB _ _ p g1 GzReadFrameP.gz_defrepC_heap_frame
                GzReadFrameP.gz_infrepC_heap_frame REPA WMB (fun _ _ => eq_refl) _).
      intros a Ha. destruct (FPA a Ha) as ((R0 & R1) & _ & R3). apply mixm_out.
      rewrite GzReadLoopInv1bP.rl1_wa_val by lia. exact R3. }
    assert (REPF : GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC mF (Lof d LBL) p g1).
    { refine (GzStateP.gzrep_agree PS _ _ mA mF _ _ p g1 GzReadFrameP.gz_defrepC_heap_frame
                GzReadFrameP.gz_infrepC_heap_frame REPA WAF (fun _ _ => eq_refl) _).
      intros a Ha. destruct (FPA a Ha) as ((R0 & R1) & R2 & R3).
      unfold mA, mixm. rewrite GzReadLoopInv1bP.rl1_wa_val by lia.
      destruct (fS a) eqn:E; [reflexivity|]. apply CH.
      - rewrite GzReadLoopInv1bP.rl1_wa_val by lia. exact E.
      - rewrite GzReadLoopInv1bP.rl1_wa_val by lia. exact R3.
      - rewrite GzReadLoopInv1bP.rl1_wa_val by lia. lia.
      - rewrite GzReadLoopInv1bP.rl1_wa_val by lia. exact R2. }
    destruct RHA3 as (RHI & RDW & RCP & RF2 & REA).
    assert (RHB : RHND mB d LBL g1) by exact (conj REPB (conj IHA (conj RHI (conj RDW (conj RCP (conj RF2 REA)))))).
    assert (RHF : RHND mF (dsx d s' e') LBL g1) by exact (conj REPF (conj IHA (conj RHI (conj RDW (conj RCP (conj F2 REA)))))).
    assert (BA1 : BAPART d LBL g1).
    { intros a Ha Hfp. exact (BA a Ha (GzReadLoopInv1bP.rl1_gzfp_ext _ p g g1 a EB ES Hfp)). }
     
    assert (PREB : GzZrC0.ZCPRE 0 0 mB st d LB LBL (Z_to_bv 64 0) spk tp fc lo B).
    { apply (inv_pre mB st d LBL fc g1 0 0 (Z_to_bv 64 0) INVB); [lia| unfold TrampSysStmt.READ_DEPTH in HD4; lia| lia|
        exact TK0| reflexivity]. }
    assert (POST : GzZrC1.ZCPOSTC spk tp LB LBL (fun _ => False) lo mB st (dsx d s' e') mF LBL fc B).
    { refine (tsys_post mB mF st d LBL fc s' e' PREB WBF MIF STKF _ SC EC).
      intros x H1 H2. unfold mB, mA, mixm.
      destruct (fW lo' hi' (bv_unsigned x)) eqn:E1; [reflexivity|].
      destruct (fS (bv_unsigned x)) eqn:E2; [reflexivity|].
      exact (CH x E2 E1 H1 H2). }
    assert (TKP : DState.d_alloc_n (dsx d s' e') <= DState.d_alloc_n d0 + GzReadP.GZREAD_TICKS_S).
    { change (DState.d_alloc_n (dsx d s' e')) with (DState.d_alloc_n d). exact (proj2 (inv_ticks mB st d LBL fc g1 INVB)). }
    split; [| split; [exact RHF| exact BA1]].
    refine (H_CALLEE mB st d LBL fc g1 mF st (dsx d s' e') LBL fc g1 (fun _ => False) INVB RHB BA1
              (fun a H => match H with end) (fun a _ H => match H with end) POST (fun x e H => or_introl H) _ _ RHF eq_refl
              (fun b0 H => or_introl H) eq_refl eq_refl (Z.le_refl _) TKP (fun b0 _ _ => eq_refl)).
    - intros x e k _ _ H3. exact (LibBlkMap.bmap_In _ _ _ _ H3).
    - intros x e _ H. exact H.
  Qed.

   
  Lemma rhinv_ae : forall g ag ef1, GzReadM.gz_rhinv g -> (ag = 0 \/ ag = 1) -> (ef1 = 0 \/ ef1 = 1) ->
    GzReadM.gz_rhinv (gz_set_eof ef1 (gz_set_again ag g)).
  Proof using.
    intros g ag ef1 (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _ & _ & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19)
      A E.
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj A (conj E (conj H11 (conj H12
             (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
  Qed.

   
  Lemma pad0_ag_of : forall pad1 jk ag v pad2, length pad1 = 4%nat ->
    GzReadSegGP.pad0_ag v (GzReadBridgeP.pad0_of pad1 jk ag pad2) = GzReadBridgeP.pad0_of pad1 jk v pad2.
  Proof using.
    intros pad1 jk ag v pad2 L. destruct pad1 as [|a1 [|a2 [|a3 [|a4 [|]]]]]; try discriminate. reflexivity.
  Qed.

  #[local] Abbreviation REP := (GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC).

   
  Lemma rep_rebuild : forall (m mF : mem) (L : N -> option block) (g : gzst) (ag ef1 : Z)
      (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    gz_rd g = true -> 0 < p -> p + 248 < 2^64 ->
    blk_is L (gz_self g) p 248 ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g -> gzrest PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g pa ma ia oa ->
    (gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
    (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> gz_apart L g p ->
    (forall a, gz_blks_fp L (gz_owned g) a -> 0 <= a < p \/ p + 248 <= a < 2^64) ->
    rw_cells PS m (p + 136)
      (GzReadBridgeP.zs_cur (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) (gz_avail_in g)
         (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no) (pick (gz_has_def g) (gz_avail_out g) ao) zr1 zr2) ->
    rw_cells PS mF p
      (GzReadSegP.gz_head (gz_have g) (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_mode g) (gz_fd g) pa
         (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) ef1 (gz_past g) (gz_level g)
         (gz_strategy g) rs (gz_skip g) 0 (gz_err g) ma (GzReadBridgeP.pad0_of pad1 (gz_junk g) ag pad2)
         (le4 (Z_to_bv 64 fn))) ->
    (forall a, p + 136 <= a < p + 248 -> mF (wa a) = m (wa a)) ->
    Frame.wmono PS m mF -> gz_s32 ag -> gz_s32 ef1 ->
    REP (mixm fS mF m) L p (gz_set_eof ef1 (gz_set_again ag g)).
  Proof using.
    intros m mF L g ag ef1 pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 RD Hp0 Hp1 Hs L1 L2 L3 L4 Hr
      Hrest Hb Hm Hap OWN CUR HEAD KEEP WM Hag Hef.
    assert (FS : forall a, p <= a < p + 248 -> mixm fS mF m (wa a) = mF (wa a)).
    { intros a Ha. apply mixm_in. rewrite GzReadLoopInv1bP.rl1_wa_val by lia. unfold fS.
      apply andb_true_intro. split; [apply Z.leb_le| apply Z.ltb_lt]; lia. }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { pose proof (GzReadBridgeP.gz_cells_unview (mixm fS mF m) p (gz_have g) (if gz_next_live g then oa + gz_next g else nx)
                    (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g)
                    ef1 (gz_past g) (gz_level g) (gz_strategy g) rs (gz_skip g) (gz_err g) ma (gz_junk g) ag fn pad1 pad2
                    (GzReadBridgeP.zs_cur (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) (gz_avail_in g)
                       (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no) (pick (gz_has_def g) (gz_avail_out g) ao)
                       zr1 zr2) L1 L2) as U.
      assert (HD' := rw_cells_local PS mF (mixm fS mF m) p _ HEAD).
      assert (CU' := rw_cells_local PS m (mixm fS mF m) (p + 136) _ CUR).
      refine (eq_ind _ (fun cs => rw_cells PS (mixm fS mF m) p cs) (U (HD' _) (CU' _)) _ _).
      - intros a Ha. cbn [GzReadSegP.gz_head cells_size csize Nat.add] in Ha. apply FS. lia.
      - intros a Ha. cbn [GzReadBridgeP.zs_cur cells_size csize Nat.add GzStateP.c4 GzStateP.c8] in Ha.
        rewrite (FS a) by lia. apply KEEP. lia.
      - assert (RD1 : gz_rd (gz_set_eof ef1 (gz_set_again ag g)) = true) by exact RD.
        unfold gz_cells. rewrite RD1. cbn [pick negb]. reflexivity. }
    do 4 (split; [assumption|]). split.
    { revert Hr Hag Hef. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
    split.
    { assert (GR : gzrest PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC (mixm fS mF m) L p g pa ma ia oa).
      { refine (GzStateP.gzrest_munch PS _ _ m (mixm fS mF m) L p g pa ma ia oa GzReadFrameP.gz_defrepC_heap_frame
                  GzReadFrameP.gz_infrepC_heap_frame Hrest Hap (mixm_wmono_l PS fS mF m WM) _).
        intros a [Ha|Ha] Hn.
        - rewrite (FS a Ha). apply KEEP. unfold gz_state_w in Hn. lia.
        - apply mixm_out. destruct (OWN a Ha) as [Hl|Hl]; rewrite GzReadLoopInv1bP.rl1_wa_val by lia; unfold fS.
          + rewrite (proj2 (Z.leb_gt p a) ltac:(lia)). reflexivity.
          + rewrite (proj2 (Z.ltb_ge a (p + 248)) ltac:(lia)), andb_false_r. reflexivity. }
      exact GR. }
    split; [exact Hb|]. split; [exact Hm| exact Hap].
  Qed.

  

  Lemma rhnd_view : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (g : gzst),
    RHND m d LBL g -> GzCallConcP.gzc_RHEAP st (LB ++ LBL) m -> ATOP <= lo -> gz_how g = COPY ->
    exists (pa ma ia oa nx rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
      rw_cells PS m p (GzReadSegP.gz_head (gz_have g) (if gz_next_live g then oa + gz_next g else nx) (gz_pos g)
          (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) (gz_eof g)
          (gz_past g) (gz_level g) (gz_strategy g) rs (gz_skip g) 0 (gz_err g) ma
          (GzReadBridgeP.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (Z_to_bv 64 fn)))
      /\ rw_cells PS m (p + 136)
           (GzReadBridgeP.zs_cur (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) (gz_avail_in g)
              (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no) (pick (gz_has_def g) (gz_avail_out g) ao)
              zr1 zr2)
      /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
      /\ (forall (mF : mem) (ag ef1 : Z), (ag = 0 \/ ag = 1) -> (ef1 = 0 \/ ef1 = 1) ->
            rw_cells PS mF p (GzReadSegP.gz_head (gz_have g) (if gz_next_live g then oa + gz_next g else nx) (gz_pos g)
                (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) ef1
                (gz_past g) (gz_level g) (gz_strategy g) rs (gz_skip g) 0 (gz_err g) ma
                (GzReadBridgeP.pad0_of pad1 (gz_junk g) ag pad2) (le4 (Z_to_bv 64 fn))) ->
            (forall a, p + 136 <= a < p + 248 -> mF (wa a) = m (wa a)) -> Frame.wmono PS m mF ->
            RHND (mixm fS mF m) d LBL (gz_set_eof ef1 (gz_set_again ag g))).
  Proof using H_ENTRY.
    intros m st d LBL g (REP & IH & (RHI & MOK) & RDW & RCP & RF2 & _ & RSZ) RH AT HC.
    destruct H_ENTRY as (Hp & Hplo & _ & Hlosp & Hsp & _).
    pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                       Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    assert (RD : gz_rd g = true) by (unfold gz_rd; rewrite (proj1 RHI); apply Z.eqb_refl).
    destruct (GzReadBridgeP.gz_cells_view m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
      as (HV & CV).
    rewrite RD in HV. cbn [pick negb] in HV. unfold GzReadBridgeP.rd_head in HV.
    exists pa, ma, ia, oa, nx, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact HV|]. split; [exact CV|]. split; [exact L1|]. split; [exact L2|]. split; [exact L3|].
    split; [exact L4|].
    intros mF ag ef1 Hag Hef HD KEEP WM.
    assert (OWN : forall a, gz_blks_fp (Lof d LBL) (gz_owned g) a -> 0 <= a < p \/ p + 248 <= a < 2^64).
    { intros a (b0 & k & Hb0 & Hk & Ha).
      assert (Hk' : In k (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Hk)).
      destruct (GzCallConcP.gzc_rheap_below st _ m k RH Hk') as (H0 & H1 & H2).
      pose proof (Hap b0 k Hb0 Hk). lia. }
    refine (conj (rep_rebuild m mF _ g ag ef1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 RD Hp
                    ltac:(lia) Hs L1 L2 L3 L4 Hr Hrest Hb Hm Hap OWN CV HD KEEP WM ltac:(unfold gz_s32; lia)
                    ltac:(unfold gz_s32; lia))
              (conj IH (conj (conj (rhinv_ae g ag ef1 RHI Hag Hef) MOK) (conj RDW (conj RCP (conj RF2 (conj _ _))))))).
    - intros H1. exfalso. exact (H1 HC).
    - intros H1. exfalso. destruct (RSZ H1) as (H2 & _). rewrite HC in H2. discriminate H2.
  Qed.

  Lemma ret_pc_grc : ret_pc (wz GzReadSegGP.PC_GRC_RET) = wz GzReadSegGP.PC_GRC_RET.
  Proof using. apply bv_eq. vm_compute. reflexivity. Qed.

  Lemma gi_read_val : wz GzReadSegGP.GI_READ = Z_to_bv 64 AddrPS.f_tramp_sys_read.
  Proof using. apply bv_eq. vm_compute. reflexivity. Qed.

  Lemma ret_pc_strerr : ret_pc (wz GzReadSegGP.PC_GRC_STRERR_RET) = wz GzReadSegGP.PC_GRC_STRERR_RET.
  Proof using. apply bv_eq. vm_compute. reflexivity. Qed.

  Lemma ret_pc_gzerr : ret_pc (wz GzReadSegGP.PC_GRC_GZERR_RET) = wz GzReadSegGP.PC_GRC_GZERR_RET.
  Proof using. apply bv_eq. vm_compute. reflexivity. Qed.

  Lemma gav_strerror_val : wz GzReadSegGP.GAV_STRERROR = Z_to_bv 64 AddrPS.f_strerror.
  Proof using. apply bv_eq. vm_compute. reflexivity. Qed.

  Lemma gav_gzerror_val : wz GzReadSegGP.GAV_GZERROR = Z_to_bv 64 AddrPS.f_gz_error.
  Proof using. apply bv_eq. vm_compute. reflexivity. Qed.

   
  Section Loop.
    Variables (mb : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (F0 : bvmap 5 word).
    Variables (lenl got : Z).
    Variables (hmode hfd hpath hsize hwant hinp houtp hdirect hhow hstart hlevel hstrategy hreset hseek hmsg : Z)
              (hpad1 hp0 : list byte) (hhave hnxt hpos heof hpast hskip herr : Z).
    Hypothesis HPRE : GzZrC0.ZCPRE 48 0 mb st d LB LBL (Z_to_bv 64 0) spk tp fc lo B.
    Hypothesis HLEN : 0 <= got /\ 0 < lenl /\ got + lenl = len.
    Hypothesis HFD : - 2^31 <= hfd < 2^31.
    Hypothesis HSTX : forall a, p <= a < p + 248 ->
      ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a.
    #[local] Abbreviation HEADC := (GzReadSegP.gz_head hhave hnxt hpos hmode hfd hpath hsize hwant hinp houtp hdirect
                                     hhow hstart heof hpast hlevel hstrategy hreset hskip hseek herr hmsg hp0 hpad1).

    Definition MEMI (m' : mem) (ac : list Z) (s' : SysState.sysS) (e' : Z) : Prop :=
      rw_cells PS m' p HEADC
      /\ TrampSysStmt.sys_cells PS GzCallConcP.gzc_SYS_B m' s' /\ rw_cells PS m' (errno_addr tp) [C4 (wz e')]
      /\ 0 <= e' < 2^31 /\ Z.of_nat (length ac) <= lenl
      /\ (exists junk, rw_cells PS m' (b + got)
            [CB (length ac) (map (Z_to_bv 8) ac); CB (Z.to_nat (lenl - Z.of_nat (length ac))) junk])
      /\ Frame.wmono PS mb m' /\ mem_inv PS m' /\ Frame.stk PS m' lo (bv_unsigned spk)
      /\ (forall x : word, fS (bv_unsigned x) = false -> fW (b + got) (b + len) (bv_unsigned x) = false ->
            ~ (lo <= bv_unsigned x < bv_unsigned spk) ->
            ~ GzCallP.gz_tsys GzCallConcP.gzc_SYS_B tp (bv_unsigned x) -> m' x = mb x)
      /\ (forall a, p + 136 <= a < p + 248 -> m' (wa a) = mb (wa a)).

    Definition LI (ac : list Z) (s' : SysState.sysS) (e' : Z) (ms : machine_state) : Prop :=
      exists m' ra'' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
        ms = MS (mkR ra'' spk gp tp t0 t1 t2 (wz p) (wz lenl) a0 a1 a2 a3 a4 a5 a6 a7 (wz (b + got)) (wz got)
                     (wz (bv_unsigned tp + -164)) (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz (Z.of_nat (length ac)))
                     (wz lenl) (wz lenl) t3 t4 t5 t6)
                F0 (wz GzReadSegGP.PC_GRC_LOOP) fc None m' (seg_rom PS)
        /\ MEMI m' ac s' e'.

    Definition LE (r : Z) (ac : list Z) (s' : SysState.sysS) (e' : Z) (ms : machine_state) : Prop :=
      exists m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
        ms = MS (mkR (wz GzReadSegGP.PC_GRC_RET) spk gp tp t0 t1 t2 (wz p) (wz lenl) (wz r) a1 a2 a3 a4 a5 a6 a7
                     (wz (b + got)) (wz got) (wz (bv_unsigned tp + -164)) (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                     (wz (if r >? 0 then Z.of_nat (length ac) - r else Z.of_nat (length ac))) (wz lenl) (wz lenl)
                     t3 t4 t5 t6)
                F0 (wz GzReadSegGP.PC_GRC_RET) fc None m' (seg_rom PS)
        /\ MEMI m' ac s' e' /\ (0 < r -> Z.of_nat (length ac) = lenl /\ r <= Z.of_nat (length ac)).

    Lemma loop_turn : forall ac s e ms, LI ac s e ms -> SysState.sys_wf s -> Z.of_nat (length ac) < lenl ->
      let '(r, e', bs, s') :=
        SysState.sys_read s e hfd (Z.min (lenl - Z.of_nat (length ac)) GzReadM.GZ_LOAD_MAX) false in
      evt PS (fun ms' => if r <=? 0 then LE r ac s' e' ms'
                         else if Z.of_nat (length ac) + r <? lenl then LI (ac ++ bs) s' e' ms'
                         else LE r (ac ++ bs) s' e' ms') ms.
    Proof using H_ENTRY H_READ HFD HLEN HPRE HSTX.
      intros ac s e ms (m' & ra'' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & EMS & MI)
        WF HAC.
      destruct MI as (HD & SC & EC & ER & ACL & (junk & BUF) & WM & MIM & STK & CH & CK).
      pose proof H_ENTRY as (Hp & Hplo & Himg & Hlosp & Hsp & Hlen & Hb & Hbe & BSt & BX & BLc & BC & BE & HF & HD1 &
                             HD2 & HD3 & HD4 & BSTK & HTK & HBB).
      destruct HLEN as (Hg0 & Hl0 & Hgl).
      pose proof spk_val as SV.
      pose proof HPRE as [DP XP].
      destruct DP as (RH & LR & ND & RA & SPB & SYS & ERR & SCH & AT & BRK).
      destruct SYS as (_ & _ & LO48 & _ & SE48 & TP164).
      destruct ERR as (_ & EF48 & ESE).
      unfold GzReadM.GZ_RD_LEN_MAX in Hlen.
      set (h := Z.of_nat (length ac)) in *.
      assert (NMIN : Z.min (lenl - h) GzReadM.GZ_LOAD_MAX = lenl - h) by (unfold GzReadM.GZ_LOAD_MAX; lia).
      rewrite NMIN.
      pose proof (GzReadFacts.sys_read_len s e hfd (lenl - h) false ltac:(lia)) as RLEN.
      pose proof (GzReadFacts.sys_read_ret_len s e hfd (lenl - h) false WF) as RRET.
      pose proof (sys_read_erange s e hfd (lenl - h) false ER) as RER.
      destruct (SysState.sys_read s e hfd (lenl - h) false) as [[[r e'] bs] s'] eqn:SR.
      cbn [fst snd] in RLEN. subst ms.
       
      eapply evt_cut.
      { refine (GzReadCopyDSegP.grc_read_any_ok p lo hmode hfd hpath hsize hwant hinp houtp hdirect hhow hstart hlevel
                  hstrategy hreset hseek hmsg hpad1 Hp ltac:(unfold GzReadSegP.GZ_STATE_SIZE; lia) Himg hp0 lenl (b + got)
                  got h hhave hnxt hpos heof hpast hskip herr (wz (bv_unsigned tp + -164)) ra'' sp gp tp t0 t1 t2
                  a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F0 fc m' HD HFD _ _ _ _); lia. }
      intros ms1 (t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & EMS1). subst ms1.
       
      assert (EE : bv_unsigned (wz e) = e) by (apply (GzReadLoopInv1bP.rl1_wa_val e); lia).
      assert (EB : bv_unsigned (wz (b + got + h)) = b + got + h) by (apply (GzReadLoopInv1bP.rl1_wa_val); lia).
      destruct (GzReadBridgeP.rw_cells_split2 m' (b + got) [CB (length ac) (map (Z_to_bv 8) ac)]
                  [CB (Z.to_nat (lenl - h)) junk] BUF) as (BUF1 & BUF2).
      cbn [cells_size csize Nat.add] in BUF2. rewrite Nat.add_0_r in BUF2. fold h in BUF2.
      assert (RDL : TrampSysStmt.read_dst_len (lenl - h) = lenl - h) by (apply rdl_small; lia).
      assert (XS : forall x, b + got + h <= x < b + got + h + (lenl - h) -> GzReadP.in_buf b len x)
        by (intros x Hx; unfold GzReadP.in_buf; lia).
      pose proof (H_READ (wz GzReadSegGP.PC_GRC_RET) spk gp tp t0' t1' t2' (wz p) (wz lenl) (wz hfd) (wz (b + got + h))
                    (wz (Z.min (lenl - h) 1073741824)) a3' a4' a5' a6' a7' (wz (b + got)) (wz got)
                    (wz (bv_unsigned tp + -164)) (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz lenl) (wz lenl)
                    t3' t4' t5' t6' F0 fc m' s (wz e) hfd (lenl - h) junk lo SC EC STK LO48 eq_refl HFD
                    ltac:(rewrite Z.min_l by lia; reflexivity) ltac:(lia)) as T.
      rewrite EE, EB, RDL in T.
      assert (EB0 : (b + got + h =? 0) = false) by (apply Z.eqb_neq; lia).
      rewrite EB0, SR in T.
      eapply evt_cut.
      { rewrite gi_read_val. refine (T (fun _ => BUF2) MIM EF48 SE48 ESE _ TP164).
        intros _. unfold TrampSysStmt.READ_DEPTH.
        split; [| split]; apply ivl_apart; try (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia);
          intros x Hx Hx2.
        - apply (BX x (XS x Hx)). left. exact Hx2.
        - apply (BSTK x (XS x Hx)). lia.
        - apply (BX x (XS x Hx)). right. left. exact Hx2. }
      intros ms2 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m'' &
                  EMS2 & MU & WM2 & MI2 & STK2 & SC2 & EC2 & BUFW).
      subst ms2. rewrite ret_pc_grc.
      specialize (BUFW ltac:(lia)).
       
      assert (STW : forall a, p <= a < p + 248 -> m'' (wa a) = m' (wa a)).
      { intros a Ha. apply MU. cbn [outside]. rewrite (GzReadLoopInv1bP.rl1_wa_val a) by lia.
        unfold TrampSysStmt.READ_DEPTH.
        split; [(lia || match goal with |- ?G => fail 100 G end)|].
        split; [intros Hx; apply (HSTX a Ha); left; exact Hx|].
        split; [intros Hx; apply (BSt a (XS a Hx)); lia|]. split; [| exact I].
        intros Hx; apply (HSTX a Ha); right; left; exact Hx. }
      assert (HDK : rw_cells PS m'' p HEADC).
      { apply (rw_cells_local PS m' m'' p _ HD). intros a Ha.
        cbn [GzReadSegP.gz_head cells_size csize Nat.add] in Ha. apply STW. lia. }
      assert (CK2 : forall a, p + 136 <= a < p + 248 -> m'' (wa a) = mb (wa a)).
      { intros a Ha. rewrite (STW a) by lia. exact (CK a Ha). }
      assert (CH2 : forall x : word, fS (bv_unsigned x) = false -> fW (b + got) (b + len) (bv_unsigned x) = false ->
                ~ (lo <= bv_unsigned x < bv_unsigned spk) ->
                ~ GzCallP.gz_tsys GzCallConcP.gzc_SYS_B tp (bv_unsigned x) -> m'' x = mb x).
      { intros x H1 H2 H3 H4. rewrite <- (CH x H1 H2 H3 H4). apply MU. cbn [outside]. unfold TrampSysStmt.READ_DEPTH.
        unfold fW in H2. apply andb_false_iff in H2.
        split; [lia|]. split; [intros Hx; apply H4; left; exact Hx|].
        split; [destruct H2 as [H2|H2]; [apply Z.leb_gt in H2| apply Z.ltb_ge in H2]; lia|]. split; [| exact I].
        intros Hx; apply H4; right; exact Hx. }
      assert (BUF1' : rw_cells PS m'' (b + got) [CB (length ac) (map (Z_to_bv 8) ac)]).
      { apply (rw_cells_local PS m' m'' _ _ BUF1). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        rewrite Nat.add_0_r in Ha. fold h in Ha.
        assert (IB : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; lia).
        apply MU. cbn [outside]. rewrite (GzReadLoopInv1bP.rl1_wa_val a) by lia. unfold TrampSysStmt.READ_DEPTH.
        split; [intros Hx; apply (BSTK a IB); lia|]. split; [intros Hx; apply (BX a IB); left; exact Hx|].
        split; [lia|]. split; [| exact I]. intros Hx; apply (BX a IB); right; left; exact Hx. }
      assert (WMB : Frame.wmono PS mb m'') by exact (wmono_tr PS mb m' m'' WM WM2).
      destruct (r <=? 0) eqn:R0.
      -  
        apply evt_done. exists m'', t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6''.
        assert (RG : (r >? 0) = false) by (apply Z.leb_le in R0; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
        rewrite RG. split; [reflexivity|]. split; [| intros HR; apply Z.leb_le in R0; lia].
        refine (conj HDK (conj SC2 (conj EC2 (conj RER (conj ACL (conj _ (conj WMB (conj MI2 (conj STK2
                  (conj CH2 CK2)))))))))).
        pose proof (cb_merge2 m'' (b + got + h) _ _ _ _ BUFW) as BW.
        assert (LBS : (length bs + (Z.to_nat (lenl - h) - length bs) = Z.to_nat (lenl - h))%nat) by lia.
        rewrite LBS in BW.
        exists (map (Z_to_bv 8) bs ++ skipn (length bs) junk).
        refine (GzReadBridgeP.rw_cells_join2 m'' (b + got) [CB (length ac) (map (Z_to_bv 8) ac)] _ BUF1' _).
        cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. fold h. exact BW.
      - apply Z.leb_gt in R0.
        assert (LBS : Z.of_nat (length bs) = r) by exact (RRET R0).
        assert (RG : (r >? 0) = true) by (rewrite Z.gtb_ltb; apply Z.ltb_lt; lia).
        assert (ACL2 : Z.of_nat (length (ac ++ bs)) <= lenl) by (rewrite length_app, Nat2Z.inj_add; lia).
        assert (BUFN : exists junk', rw_cells PS m'' (b + got)
                  [CB (length (ac ++ bs)) (map (Z_to_bv 8) (ac ++ bs));
                   CB (Z.to_nat (lenl - Z.of_nat (length (ac ++ bs)))) junk']).
        { exists (skipn (length bs) junk).
          destruct (GzReadBridgeP.rw_cells_split2 m'' (b + got + h) [CB (length bs) (map (Z_to_bv 8) bs)]
                      [CB (Z.to_nat (lenl - h) - length bs) (skipn (length bs) junk)] BUFW) as (W1 & W2).
          cbn [cells_size csize Nat.add] in W2. rewrite Nat.add_0_r in W2.
          assert (J := GzReadBridgeP.rw_cells_join2 m'' (b + got) [CB (length ac) (map (Z_to_bv 8) ac)]
                         [CB (length bs) (map (Z_to_bv 8) bs)] BUF1'
                         ltac:(cbn [cells_size csize Nat.add]; rewrite Nat.add_0_r; fold h; exact W1)).
          cbn [app] in J. apply cb_merge2 in J.
          assert (J2 := GzReadBridgeP.rw_cells_join2 m'' (b + got) _ _ J
                          ltac:(cbn [cells_size csize Nat.add]; rewrite Nat.add_0_r, Nat2Z.inj_add; fold h;
                                rewrite Z.add_assoc; exact W2)).
          cbn [app] in J2. rewrite length_app, map_app.
          replace (Z.to_nat (lenl - Z.of_nat (length ac + length bs))) with (Z.to_nat (lenl - h) - length bs)%nat
            by (rewrite Nat2Z.inj_add; lia).
          exact J2. }
        destruct (h + r <? lenl) eqn:R1.
        + apply Z.ltb_lt in R1.
          eapply evt_cut.
          { exact (GzReadSegGP.grc_more_ok p lo Hp ltac:(unfold GzReadSegP.GZ_STATE_SIZE; lia) Himg lenl (b + got) got h r
                     (wz (bv_unsigned tp + -164)) sp gp tp t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7''
                     t3'' t4'' t5'' t6'' F0 fc m'' ltac:(lia) R0 R1 ltac:(lia)). }
          intros ms3 (a1''' & EMS3). subst ms3. apply evt_done.
          exists m'', (wz GzReadSegGP.PC_GRC_RET), t0'', t1'', t2'', (wz r), a1''', a2'', a3'', a4'', a5'', a6'', a7'',
            t3'', t4'', t5'', t6''.
          split; [rewrite length_app, Nat2Z.inj_add, LBS; reflexivity|].
          exact (conj HDK (conj SC2 (conj EC2 (conj RER (conj ACL2 (conj BUFN (conj WMB (conj MI2 (conj STK2
                   (conj CH2 CK2)))))))))).
        + apply evt_done.
          exists m'', t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6''.
          rewrite RG. split.
          * rewrite length_app, Nat2Z.inj_add, LBS. replace (h + r - r) with h by lia. reflexivity.
          * split; [| intros _; apply Z.ltb_ge in R1; rewrite length_app, Nat2Z.inj_add, LBS; split; lia].
            exact (conj HDK (conj SC2 (conj EC2 (conj RER (conj ACL2 (conj BUFN (conj WMB (conj MI2 (conj STK2
                     (conj CH2 CK2)))))))))).
    Qed.

     
    Lemma loop_all : forall s ms, LI [] s 0 ms -> SysState.sys_wf s ->
      evt PS (fun ms' => let '(r, ac, s', e') := GzLoadKitP.load_run (S (Z.to_nat lenl)) hfd lenl [] s 0 in
                         LE r ac s' e' ms') ms.
    Proof using H_ENTRY H_READ HFD HLEN HPRE HSTX.
      intros s ms HI WF. destruct HLEN as (_ & HL & _).
      exact (GzLoadKitP.load_loop_evt PS hfd lenl LI LE loop_turn [] s 0 ms HI WF ltac:(cbn; lia)).
    Qed.
  End Loop.

  #[local] Abbreviation PGRPINV := (@GzReadLoopInvP.PGRPINV rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation INVR := (@GzReadLoopInvP.INVR rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                   s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).

   
  Lemma pgrp_build : forall (m mF : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g g1 : gzst)
      (acc bytes : list Z) (sy1 : SysState.sysS) (er1 : Z) (junk : list byte),
    INVK m st d LBL fc g -> RHND m d LBL g -> BAPART d LBL g -> GzReadLoopInvP.BUFR b len m acc ->
    GzReadLoopInvP.POSR g1 acc ->
    gz_self g1 = gz_self g -> gz_blks g1 = gz_blks g ->
    RHND (mixm fS mF m) d LBL g1 -> GzReadPW2.rd_f2s g1 (dsx d sy1 er1) ->
    Frame.wmono PS m mF -> mem_inv PS mF -> Frame.stk PS mF lo (bv_unsigned spk) ->
    (forall x : word, fS (bv_unsigned x) = false ->
       fW (b + Z.of_nat (length acc)) (b + len) (bv_unsigned x) = false ->
       ~ (lo <= bv_unsigned x < bv_unsigned spk) -> ~ GzCallP.gz_tsys GzCallConcP.gzc_SYS_B tp (bv_unsigned x) ->
       mF x = m x) ->
    TrampSysStmt.sys_cells PS GzCallConcP.gzc_SYS_B mF sy1 ->
    rw_cells PS mF (errno_addr tp) [C4 (Z_to_bv 64 er1)] ->
    Z.of_nat (length acc) + Z.of_nat (length bytes) <= len ->
    rw_cells PS mF (b + Z.of_nat (length acc))
      [CB (length bytes) (map (Z_to_bv 8) bytes);
       CB (Z.to_nat (len - Z.of_nat (length acc) - Z.of_nat (length bytes))) junk] ->
    PGRPINV mF st (dsx d sy1 er1) LBL fc g1 acc bytes.
  Proof using H_BSTORE H_CALLEE H_ENTRY H_STORE.
    intros m mF st d LBL fc g g1 acc bytes sy1 er1 junk INV RH BA (BB & _ & BL) PO ES EB RHA F2 WM MIF STKF CH SC EC
      HL BUF.
    pose proof H_ENTRY as (Hp & Hplo & Himg & Hlosp & Hsp & Hlen & Hb & Hbe & BSt & BX & BLc & BC & BE & _).
    pose proof H_ENTRY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BSTK & _).
    pose proof spk_val as SV.
    destruct (invk_turn_step m mF st d LBL fc g g1 sy1 er1 (b + Z.of_nat (length acc)) (b + len) INV RH BA ES EB RHA F2
                WM MIF STKF ltac:(lia) ltac:(lia) CH SC EC) as (INV' & RH' & BA').
    refine (conj INV' (conj RH' (conj _ (conj PO BA')))).
     
    assert (BB' : rw_cells PS mF b [CB (length acc) (map (Z_to_bv 8) acc)]).
    { apply (rw_cells_local PS m mF b _ BB). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      rewrite Nat.add_0_r in Ha.
      assert (IB : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; lia).
      assert (WA : bv_unsigned (wa a) = a) by (apply GzReadLoopInv1bP.rl1_wa_val; lia).
      apply CH; rewrite WA.
      - unfold fS. destruct (p <=? a) eqn:E1; [| reflexivity]. destruct (a <? p + 248) eqn:E2; [| reflexivity].
        exfalso. apply Z.leb_le in E1. apply Z.ltb_lt in E2. exact (BSt a IB ltac:(lia)).
      - unfold fW. rewrite (proj2 (Z.leb_gt (b + Z.of_nat (length acc)) a) ltac:(lia)). reflexivity.
      - intros Hx. apply (BSTK a IB). lia.
      - intros T. apply (BX a IB). destruct T as [T|T]; [left; exact T| right; left; exact T]. }
    assert (J := GzReadBridgeP.rw_cells_join2 mF b _ _ BB'
                   ltac:(cbn [cells_size csize Nat.add]; rewrite Nat.add_0_r; exact BUF)).
    cbn [app] in J. apply cb_merge_hd in J.
    destruct (GzReadBridgeP.rw_cells_split2 mF b [CB (length acc + length bytes) _] [_] J) as (J1 & J2).
    cbn [cells_size csize Nat.add] in J2. rewrite Nat.add_0_r in J2.
    split; [| split].
    - unfold GzReadP.buf_bytes. rewrite length_app, map_app. exact J1.
    - exists junk. rewrite length_app. rewrite Nat2Z.inj_add in *.
      replace (Z.to_nat (len - (Z.of_nat (length acc) + Z.of_nat (length bytes))))
        with (Z.to_nat (len - Z.of_nat (length acc) - Z.of_nat (length bytes))) by (f_equal; lia).
      exact J2.
    - rewrite length_app, Nat2Z.inj_add. exact HL.
  Qed.

   
  Lemma end_keep : forall (m mE mF : mem) (sy1 : SysState.sysS) (er1 got : Z) (bytes : list Z) (junk : list byte),
    (forall a, p <= a < p + 248 -> ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a) ->
    (bv_unsigned tp + -160 <= p \/ p + 248 <= bv_unsigned tp + -164) -> 164 <= bv_unsigned tp -> 0 <= got ->
    TrampSysStmt.sys_cells PS GzCallConcP.gzc_SYS_B mE sy1 ->
    rw_cells PS mE (errno_addr tp) [C4 (Z_to_bv 64 er1)] ->
    Frame.stk PS mE lo (bv_unsigned spk) -> Frame.wmono PS m mE ->
    (forall x : word, fS (bv_unsigned x) = false -> fW (b + got) (b + len) (bv_unsigned x) = false ->
       ~ (lo <= bv_unsigned x < bv_unsigned spk) -> ~ GzCallP.gz_tsys GzCallConcP.gzc_SYS_B tp (bv_unsigned x) ->
       mE x = m x) ->
    (forall a, p + 136 <= a < p + 248 -> mE (wa a) = m (wa a)) ->
    Z.of_nat (length bytes) <= len - got ->
    rw_cells PS mE (b + got) [CB (length bytes) (map (Z_to_bv 8) bytes);
                              CB (Z.to_nat (len - got - Z.of_nat (length bytes))) junk] ->
    Frame.munch [(p, p + 136)] mE mF -> Frame.wmono PS mE mF ->
    TrampSysStmt.sys_cells PS GzCallConcP.gzc_SYS_B mF sy1
    /\ rw_cells PS mF (errno_addr tp) [C4 (Z_to_bv 64 er1)]
    /\ Frame.stk PS mF lo (bv_unsigned spk) /\ Frame.wmono PS m mF
    /\ (forall x : word, fS (bv_unsigned x) = false -> fW (b + got) (b + len) (bv_unsigned x) = false ->
          ~ (lo <= bv_unsigned x < bv_unsigned spk) -> ~ GzCallP.gz_tsys GzCallConcP.gzc_SYS_B tp (bv_unsigned x) ->
          mF x = m x)
    /\ (forall a, p + 136 <= a < p + 248 -> mF (wa a) = m (wa a))
    /\ rw_cells PS mF (b + got) [CB (length bytes) (map (Z_to_bv 8) bytes);
                                 CB (Z.to_nat (len - got - Z.of_nat (length bytes))) junk].
  Proof using H_ENTRY.
    intros m mE mF sy1 er1 got bytes junk HSTX ERS T164 G0 SC EC STK WM CH CK BL BUF MU WF.
    pose proof H_ENTRY as (Hp & Hplo & Himg & Hlosp & Hsp & Hlen & Hb & Hbe & BSt & _).
    pose proof STK as (STK0 & STK1 & _).
    assert (K2 : forall a, 0 <= a < 2^64 -> ~ (p <= a < p + 136) -> mF (wa a) = mE (wa a)).
    { intros a H0 Ha. apply MU. rewrite (GzReadLoopInv1bP.rl1_wa_val a H0). cbn [outside]. split; [exact Ha| exact I]. }
    split.
    { apply (sys_cells_keep mE mF _ SC WF). intros a Ha. apply K2.
      - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. clear - Ha; lia.
      - intros Hs. apply (HSTX a ltac:(clear - Hs; lia)). left. exact Ha. }
    split.
    { apply (rw_cells_local PS mE mF _ _ EC). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      pose proof (bv_unsigned_in_range _ tp) as H. change (bv_modulus 64) with (2^64) in H.
      apply K2; clear - Ha ERS H T164; lia. }
    split.
    { apply (stk_keep PS mE mF lo _ STK). intros a Ha. apply K2; clear - Ha STK0 STK1 Hplo; lia. }
    split; [exact (wmono_tr PS m mE mF WM WF)|].
    split.
    { intros x H1 H2 H3 H4. rewrite <- (CH x H1 H2 H3 H4). apply MU. cbn [outside]. split; [| exact I].
      unfold fS in H1. apply andb_false_iff in H1.
      destruct H1 as [H1|H1]; [apply Z.leb_gt in H1| apply Z.ltb_ge in H1]; clear - H1; lia. }
    split.
    { intros a Ha. rewrite (K2 a) by (clear - Ha Hp Hplo Hlosp Hsp; pose proof (bv_unsigned_in_range _ sp); lia).
      exact (CK a Ha). }
    apply (rw_cells_local PS mE mF _ _ BUF). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
    assert (IB : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; clear - Ha G0 BL; lia).
    apply K2; [clear - IB Hb Hbe; unfold GzReadP.in_buf in IB; lia|]. intros Hx. apply (BSt a IB). clear - Hx; lia.
  Qed.

   
  Definition gok (g : gzst) (r : Z) : gzst :=
    if r =? 0 then gz_set_eof 1 (gz_set_again 0 g)
    else if r <? 0 then gz_set_again 1 (gz_set_again 0 g) else gz_set_again 0 g.

  

  Lemma copyd_mach_ok : forall (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32)
      (m : mem) (ms : machine_state) (r : Z) (bytes : list Z) (sy1 : SysState.sysS) (er1 : Z),
    INVR m st d LBL fc g acc -> 0 < len - Z.of_nat (length acc) ->
    GzReadLoopInvP.C_COPYD (len - Z.of_nat (length acc)) g ->
    GzReadLoopInvP.MAINMS sp gp tp p ms (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc))
      (Z.of_nat (length acc)) m fc ->
    GzLoadKitP.load_run (S (Z.to_nat (len - Z.of_nat (length acc)))) (gz_fd g) (len - Z.of_nat (length acc)) []
      (DslZlibS.zt_sys (DState.d_t d)) 0 = (r, bytes, sy1, er1) ->
    (0 <= r \/ (er1 = SysState.EAGAIN /\ bytes <> [])) ->
    evt PS (fun ms' => exists m', PGRPINV m' st (dsx d sy1 er1) LBL fc (gok g r) acc bytes
                       /\ GzReadLoopInvP.PGRPMS sp gp tp p ms' (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc))
                            (Z.of_nat (length acc)) (Z.of_nat (length bytes)) 0 m' fc) ms.
  Proof using H_BSTORE H_CALLEE H_ENTRY H_READ H_STORE.
    intros acc g d st LBL fc m ms r bytes sy1 er1 (INV & RH & BF & PO & BA) HL0 HC MMS LR HOK.
    pose proof H_ENTRY as (Hp & Hplo & Himg & Hlosp & Hsp & Hlen & Hb & Hbe & BSt & BX & BLc & BC & BE & HF & HD1 &
                           HD2 & HD3 & HD4 & BSTK & HTK & HBB).
    unfold GzReadM.GZ_RD_LEN_MAX in Hlen.
    pose proof spk_val as SV.
    set (got := Z.of_nat (length acc)) in *.
    set (lenl := len - got) in *.
    assert (G0 : 0 <= got) by (unfold got; lia).
    destruct (inv_mem m st d LBL fc g INV) as (MI & RHP & LRL & STK).
    assert (TK0 : DState.d_alloc_n d + 0 < 2^31).
    { apply (inv_tick m st d LBL fc g 0 INV HTK). unfold GzReadPW2.GZFETCH_TICKS_W. lia. }
    assert (HPRE : GzZrC0.ZCPRE 48 0 m st d LB LBL (wz 0) spk tp fc lo B).
    { apply (inv_pre m st d LBL fc g 48 0 (wz 0) INV); [lia| unfold TrampSysStmt.READ_DEPTH in HD4; lia| lia|
        exact TK0| reflexivity]. }
    pose proof HPRE as [DP XP].
    destruct DP as (RH0 & LR0 & ND & RA & SPB & SYS & ERR & SCH & AT & BRK).
    destruct SYS as (SC0 & _ & LO48 & _ & SE48 & TP164).
    destruct ERR as (EC0 & EF48 & ESE).
    destruct XP as (ETP & _).
    destruct HC as (HAV & HEA & HNL & HSZ & HCP).
    pose proof RH as (REP & IH & (RHI & MOK) & RDW & RCP & RF2 & REA).
    assert (AV0 : gz_avail_in g = 0) by exact (RCP HCP).
    assert (EF0 : gz_eof g = 0) by (destruct (Z.eq_dec (gz_eof g) 0); [assumption| exfalso; apply HEA; split; assumption]).
    pose proof RHI as (_ & _ & _ & _ & _ & RAV & _ & _ & _ & _ & _ & _ & _ & _ & RSZM & _).
    rewrite Z.min_l in HSZ by lia.
    destruct (rhnd_view m st d LBL g RH RHP AT HCP) as (pa & ma & ia & oa & nx & rs & fn & ni & no & ao & pad1 & pad2 &
      zr1 & zr2 & HV & CV & L1 & L2 & L3 & L4 & REB).
    pose proof (zs_cur_head m (p + 136) _ _ _ _ zr1 zr2 L3 L4 CV) as ZP.
    destruct MMS as (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x25 & x26 & x27 & t3 & t4 &
      t5 & t6 & EMS).
    subst ms.
    assert (HSTX : forall a, p <= a < p + 248 ->
              ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a).
    { intros a Ha. rewrite ETP. apply (GzCallConcP.gzc_heap_apart_xsys st _ m a RHP).
      apply GzReadLoopInv1bP.rl1_in_blks_app_l. exact (GzReadLoopInv1bP.rl1_state_listed LB p m d LBL g RH a Ha). }
    assert (ERL : bv_unsigned tp + -160 <= lo).
    { assert (T1 : GzCallP.gz_tsys GzCallConcP.gzc_SYS_B (wz GzCallConcP.gzc_RATP) (bv_unsigned tp + -161))
        by (right; rewrite <- ETP; lia).
      pose proof (GzCallConcP.gzc_tsys_below _ T1). lia. }
    assert (ERS : bv_unsigned tp + -160 <= p \/ p + 248 <= bv_unsigned tp + -164).
    { pose proof (ivl_apart p 248 (bv_unsigned tp + -164) (bv_unsigned tp + -160) ltac:(lia) ltac:(lia)
                    ltac:(intros x Hx Hx2; apply (HSTX x Hx); right; left; lia)). lia. }
    rewrite HAV in HV.
    eapply evt_cut.
    { refine (GzReadSegGP.grmg_to_copy_ok p lo (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g)
               (gz_how g) (gz_start g) (gz_level g) (gz_strategy g) rs 0 ma (le4 (wz fn))
               (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) (w8at zr1 4) (w8at zr2 4)
               (firstn 4 zr1) (firstn 4 zr2) Hp _ Himg
               (GzReadBridgeP.pad0_of pad1 (gz_junk g) (gz_again g) pad2) lenl (b + got) got
               (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_eof g) (gz_past g) (gz_skip g) (gz_err g)
               (gz_avail_in g) (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no)
               (pick (gz_has_def g) (gz_avail_out g) ao) (wz (DslZlibS.zt_errno (DState.d_t d)))
               ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 F' fc m HV ZP
               (or_introl EF0) HCP _ _ _ _ EC0 TP164 ERL ERS MI).
      1: (unfold GzReadSegP.GZ_STATE_SIZE; lia).
      1: liaq.
      1: liaq.
      1: liaq.
      1: liaq. }
    intros ms1 (ra'' & a0' & a1' & m1' & EMS1 & HD1' & EC1 & MU1 & WM1 & MI1). subst ms1.
    pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr &
                       _).
    destruct Hr as (_ & _ & _ & HFD & _). unfold gz_s32 in HFD.
    destruct RF2 as (RF2a & WF0 & ER0).
     
    assert (K1 : forall a, 0 <= a < 2^64 -> ~ (p <= a < p + 248) ->
              ~ (bv_unsigned tp + -164 <= a < bv_unsigned tp + -160) -> m1' (wa a) = m (wa a)).
    { intros a H0 Ha Hb2. apply MU1. rewrite (GzReadLoopInv1bP.rl1_wa_val a H0). cbn [outside].
      split; [liaq|]. split; [exact Hb2| exact I]. }
    pose proof STK as (STK0 & STK1 & _).
     
    eapply evt_cut.
    { eapply loop_all with (mb := m) (st := st) (d := d) (LBL := LBL) (fc := fc) (F0 := F') (lenl := lenl) (got := got)
        (hmode := gz_mode g) (hfd := gz_fd g) (hpath := pa) (hsize := gz_size g) (hwant := gz_want g) (hinp := ia)
        (houtp := oa) (hdirect := gz_direct g) (hhow := gz_how g) (hstart := gz_start g) (hlevel := gz_level g)
        (hstrategy := gz_strategy g) (hreset := rs) (hseek := 0) (hmsg := ma) (hpad1 := le4 (wz fn))
        (hp0 := GzReadSegGP.pad0_ag 0 (GzReadBridgeP.pad0_of pad1 (gz_junk g) (gz_again g) pad2)) (hhave := 0)
        (hnxt := if gz_next_live g then oa + gz_next g else nx) (hpos := gz_pos g) (heof := gz_eof g)
        (hpast := gz_past g) (hskip := gz_skip g) (herr := gz_err g) (s := DslZlibS.zt_sys (DState.d_t d)).
      - exact HPRE.
      - liaq.
      - exact HFD.
      - exact HSTX.
      - exists m1', ra'', t0, t1, t2, a0', a1', a2, a3, a4, a5, a6, a7, t3, t4, t5, t6. split; [reflexivity|].
        split; [exact HD1'|]. split.
        { apply (sys_cells_keep m m1' _ SC0 WM1). intros a Ha. apply K1.
          - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. liaq.
          - intros Hs. apply (HSTX a Hs). left. exact Ha.
          - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. liaq. }
        split; [exact EC1|]. split; [liaq|]. split; [cbn; liaq|]. split.
        { destruct BF as (_ & (junk & BJ) & _). exists junk. cbn [length map]. rewrite Z.sub_0_r.
          apply rw_cells_cb0. apply (rw_cells_local PS m m1' _ _ BJ). intros a Ha.
          cbn [cells_size csize Nat.add] in Ha. rewrite Nat.add_0_r in Ha.
          assert (IB : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; clear - Ha HL0 G0; lia).
          apply K1; [clear - Ha Hb Hbe HL0 G0; lia| exact (BSt a IB)|].
          intros Hx. apply (BX a IB). right. left. clear - Hx; lia. }
        split; [exact WM1|]. split; [exact MI1|]. split.
        { apply (stk_keep PS m m1' lo _ STK). intros a Ha. apply K1; clear - Ha STK0 STK1 Hplo ERL; lia. }
        split.
        { intros x H1 H2 H3 H4. apply MU1. cbn [outside]. split; [| split; [| exact I]].
          - unfold fS in H1. apply andb_false_iff in H1.
            destruct H1 as [H1|H1]; [apply Z.leb_gt in H1| apply Z.ltb_ge in H1]; liaq.
          - intros Hx. apply H4. right. liaq. }
        intros a Ha. apply MU1. rewrite (GzReadLoopInv1bP.rl1_wa_val a) by liaq. cbn [outside].
        split; [liaq|]. split; [liaq| exact I].
      - exact WF0. }
    intros ms2 HLE. rewrite LR in HLE.
    destruct HLE as (mE & t0e & t1e & t2e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & EMSE &
                     (HDE & SCE & ECE & ERE & ACLE & (junkE & BUFE) & WME & MIE & STKE & CHE & CKE) & RFULL).
    subst ms2.
     
    destruct (load_run_keep _ _ _ _ _ _ _ _ _ _ LR ltac:(cbn; lia)) as (SZK & NOK & WFK).
    assert (F2G : forall g1, gz_fd g1 = gz_fd g -> GzReadPW2.rd_f2s g1 (dsx d sy1 er1)).
    { intros g1 Efd. split; [| split; [exact (WFK WF0)| cbn; lia]].
      intros Hd. change (DslZlibS.zt_sys (DState.d_t (dsx d sy1 er1))) with sy1 in *. rewrite SZK.
      apply RF2a. intros Hn. apply Hd. rewrite Efd. exact (NOK Hn). }
    rewrite HAV in REB.
    assert (L16 : (12 <= length (GzReadBridgeP.pad0_of pad1 (gz_junk g) (gz_again g) pad2))%nat).
    { unfold GzReadBridgeP.pad0_of. rewrite !length_app, L1, L2, !length_le4. lia. }
    rewrite pad0_ag_of in HDE by exact L1.
    destruct (Z.lt_trichotomy r 0) as [RN|[RZ|RP]].
    -  
      destruct HOK as [HOK|(EAG & BNE)]; [lia|].
      pose proof (load_run_neg _ _ _ _ _ _ _ _ _ _ LR ltac:(cbn; lia) RN) as RM1. subst r.
      assert (BL0 : 0 < Z.of_nat (length bytes)) by (destruct bytes; [contradiction| cbn; lia]).
      cbn [Z.gtb Z.compare].
      subst er1. unfold SysState.EAGAIN in ECE.
      eapply evt_cut.
      { exact (GzReadSegGP.grc_err_again_ok p lo (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g)
                 (gz_how g) (gz_start g) (gz_level g) (gz_strategy g) rs 0 ma (le4 (wz fn)) Hp
                 ltac:(unfold GzReadSegP.GZ_STATE_SIZE; liaq) Himg
                 (GzReadBridgeP.pad0_of pad1 (gz_junk g) (gz_again g) pad2) lenl (b + got) got (Z.of_nat (length bytes))
                 (bv_unsigned tp + -164) 0 (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_eof g)
                 (gz_past g) (gz_skip g) (gz_err g) sp gp tp t0e t1e t2e a1e a2e a3e a4e a5e a6e a7e t3e t4e t5e t6e F'
                 fc mE ltac:(rewrite pad0_ag_of by exact L1; exact HDE) L16 ECE
                 ltac:(unfold GzReadSegP.GZ_STATE_SIZE; liaq) ltac:(liaq) MIE). }
      intros ms3 (a1f & mF & EMS3 & HDF & MUF & WMF & MIF). subst ms3.
      destruct (end_keep m mE mF sy1 SysState.EAGAIN got bytes junkE HSTX ERS TP164 G0 SCE ECE STKE WME CHE CKE ACLE
                  BUFE MUF WMF) as (SCF & ECF & STKF & WMmF & CHF & CKF & BUFF).
      apply evt_done. exists mF. split.
      + unfold gok. cbn [Z.eqb Z.ltb Z.compare]. rewrite (again_eof_swap g EF0).
        refine (pgrp_build m mF st d LBL fc g (gz_set_eof 0 (gz_set_again 1 g)) acc bytes sy1 SysState.EAGAIN junkE
                  INV RH BA BF PO eq_refl eq_refl
                  (REB mF 1 0 (or_intror eq_refl) (or_introl eq_refl) _ CKF WMmF) (F2G _ eq_refl) WMmF MIF STKF CHF
                  SCF ECF _ BUFF).
        2: liaq.
        rewrite pad0_ag_of in HDF by exact L1. rewrite EF0 in HDF. exact HDF.
      + exists F', (wz GzReadSegGP.PC_GRC_RET), t0e, t1e, t2e, a1f, a2e, a3e, a4e, a5e, a6e, a7e,
          (wz (bv_unsigned tp + -164)), (wz lenl), (wz lenl), t3e, t4e, t5e, t6e. reflexivity.
    -  
      subst r. cbn [Z.gtb Z.compare].
      assert (LL : lenl < 2^31) by (clear - Hlen G0; unfold lenl; lia).
      assert (BLL : 0 <= Z.of_nat (length bytes) < 2^31) by (clear - ACLE LL; lia).
      eapply evt_cut.
      { exact (GzReadSegGP.grc_eof_ok p lo (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g)
                 (gz_how g) (gz_start g) (gz_level g) (gz_strategy g) rs 0 ma (le4 (wz fn)) Hp
                 ltac:(unfold GzReadSegP.GZ_STATE_SIZE; clear - Hplo; lia) Himg
                 (GzReadSegGP.pad0_ag 0 (GzReadBridgeP.pad0_of pad1 (gz_junk g) (gz_again g) pad2)) lenl (b + got) got
                 (Z.of_nat (length bytes)) 0 (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_eof g)
                 (gz_past g) (gz_skip g) (gz_err g) (wz (bv_unsigned tp + -164)) sp gp tp t0e t1e t2e a1e a2e a3e a4e
                 a5e a6e a7e t3e t4e t5e t6e F' fc mE ltac:(rewrite pad0_ag_of by exact L1; exact HDE)
                 BLL LL MIE). }
      intros ms3 (a1f & mF & EMS3 & HDF & MUF & WMF & MIF). subst ms3.
      destruct (end_keep m mE mF sy1 er1 got bytes junkE HSTX ERS TP164 G0 SCE ECE STKE WME CHE CKE ACLE BUFE MUF WMF)
        as (SCF & ECF & STKF & WMmF & CHF & CKF & BUFF).
      apply evt_done. exists mF. split.
      + unfold gok. cbn [Z.eqb].
        refine (pgrp_build m mF st d LBL fc g (gz_set_eof 1 (gz_set_again 0 g)) acc bytes sy1 er1 junkE INV RH BA BF
                  PO eq_refl eq_refl
                  (REB mF 0 1 (or_introl eq_refl) (or_intror eq_refl) _ CKF WMmF) (F2G _ eq_refl) WMmF MIF STKF CHF
                  SCF ECF _ BUFF).
        2: liaq.
        rewrite pad0_ag_of in HDF by exact L1. exact HDF.
      + exists F', (wz GzReadSegGP.PC_GRC_RET), t0e, t1e, t2e, a1f, a2e, a3e, a4e, a5e, a6e, a7e,
          (wz (bv_unsigned tp + -164)), (wz lenl), (wz lenl), t3e, t4e, t5e, t6e. reflexivity.
    -  
      destruct (RFULL RP) as (RF1 & RF2').
      assert (RG : (r >? 0) = true) by (rewrite Z.gtb_ltb; apply Z.ltb_lt; exact RP).
      rewrite RG.
      eapply evt_cut.
      assert (LL : lenl < 2^31) by (clear - Hlen G0; unfold lenl; lia).
      { exact (GzReadSegGP.grc_full_ok p lo Hp ltac:(unfold GzReadSegP.GZ_STATE_SIZE; clear - Hplo; lia) Himg lenl
                 (b + got) got (Z.of_nat (length bytes) - r) r (wz (bv_unsigned tp + -164)) sp gp tp t0e t1e t2e a1e a2e
                 a3e a4e a5e a6e a7e t3e t4e t5e t6e F' fc mE ltac:(clear - RF2'; lia) RP ltac:(clear - RF1; lia)
                 ltac:(clear - RF1; lia) LL). }
      intros ms3 (a1f & EMS3). subst ms3.
      apply evt_done. exists mE. split.
      + assert (GK : gok g r = gz_set_eof 0 (gz_set_again 0 g)).
        { unfold gok. rewrite (proj2 (Z.eqb_neq r 0) ltac:(lia)), (proj2 (Z.ltb_ge r 0) ltac:(lia)).
          symmetry. exact (eof_noop g 0 EF0). }
        rewrite GK.
        refine (pgrp_build m mE st d LBL fc g (gz_set_eof 0 (gz_set_again 0 g)) acc bytes sy1 er1 junkE INV RH BA BF
                  PO eq_refl eq_refl
                  (REB mE 0 0 (or_introl eq_refl) (or_introl eq_refl) _ CKE WME) (F2G _ eq_refl) WME MIE STKE CHE
                  SCE ECE ltac:(liaq) BUFE).
        rewrite EF0 in HDE. exact HDE.
      + exists F', (wz GzReadSegGP.PC_GRC_RET), t0e, t1e, t2e, a1f, a2e, a3e, a4e, a5e, a6e, a7e,
          (wz (bv_unsigned tp + -164)), (wz lenl), (wz lenl), t3e, t4e, t5e, t6e.
        replace (Z.of_nat (length bytes) - r + r) with (Z.of_nat (length bytes)) by lia. reflexivity.
  Qed.

   
  Definition gerr (g : gzst) (e : Z) : gzst :=
    if e =? SysState.EAGAIN then gz_set_again 1 (gz_set_again 0 g) else gz_set_again 0 g.

   
  Lemma res_msg_of_ro : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (g : gzst) (a : Z) (s : list Z),
    GzStrErrCalleeS.ro_cstr PS m a s -> RHND m d LBL g -> GzCallConcP.gzc_RHEAP st (LB ++ LBL) m ->
    GzReadErrStepP.RES_MSG m (LB ++ LBL) spk tp (Lof d LBL) p g (wz a) (Some s).
  Proof using.
    intros m st d LBL g a s (A0 & A47 & AB & AF & AL & ARO & (slack & SB & SL)) RH RHP.
    assert (WA : bv_unsigned (wz a) = a) by (apply GzReadLoopInv1bP.rl1_wa_val; lia).
    unfold GzReadErrStepP.RES_MSG. rewrite WA.
    split; [| split; [lia| split; [exact AL|]]].
    - unfold GzOpenS.cstr, GzCallP.cstr_at. split; [exact AB|]. split; [exact AF|].
      unfold GzReadLoopInvP.ROSTR. intros i Hi. apply ARO. lia.
    - exists slack. split; [unfold GzOpenS.msg_slack; split; [exact SB| lia]|]. split.
      + unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. apply ARO. lia.
      + split; [| lia].
        intros x Hx HX. pose proof (ARO x ltac:(lia)) as RO1.
        assert (IB : GzCallP.gz_in_blks (LB ++ LBL) x).
        { apply GzReadLoopInv1bP.rl1_in_blks_app_l.
          destruct HX as [HX|[HX|(bm & _ & (b0 & k & _ & Hk & Hx2))]].
          - exact (GzReadLoopInv1bP.rl1_state_listed LB p m d LBL g RH x ltac:(lia)).
          - exact (GzReadLoopInv1bP.rl1_state_listed LB p m d LBL g RH x ltac:(lia)).
          - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hx2]. }
        pose proof (GzRheapRoP.gzc_rheap_not_ro st (LB ++ LBL) m x RHP IB). congruence.
  Qed.

  

  Lemma copyd_mach_err : forall (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32)
      (m : mem) (ms : machine_state) (r : Z) (bytes : list Z) (sy1 : SysState.sysS) (er1 : Z),
    INVR m st d LBL fc g acc -> 0 < len - Z.of_nat (length acc) ->
    GzReadLoopInvP.C_COPYD (len - Z.of_nat (length acc)) g ->
    GzReadLoopInvP.MAINMS sp gp tp p ms (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc))
      (Z.of_nat (length acc)) m fc ->
    GzLoadKitP.load_run (S (Z.to_nat (len - Z.of_nat (length acc)))) (gz_fd g) (len - Z.of_nat (length acc)) []
      (DslZlibS.zt_sys (DState.d_t d)) 0 = (r, bytes, sy1, er1) ->
    r < 0 -> ~ (er1 = SysState.EAGAIN /\ bytes <> []) ->
    evt PS (fun ms' => exists (m' : mem) (M : Z) (F'' : bvmap 5 word) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
              ms' = MS (mkR (wz GzReadSegGP.PC_GRC_GZERR_RET) spk gp tp t0 t1 t2 (wz p) (wz (len - Z.of_nat (length acc)))
                            (wz p) (wz (-1)) (wz M) a3 a4 a5 a6 a7 (wz (b + Z.of_nat (length acc)))
                            (wz (Z.of_nat (length acc))) (wz (bv_unsigned tp + -164)) (wz (-1)) (wz 1) (wz 4294967295)
                            (wz 11) (wz (Z.of_nat (length bytes))) (wz (len - Z.of_nat (length acc)))
                            (wz (len - Z.of_nat (length acc))) t3 t4 t5 t6)
                       F'' (Z_to_bv 64 AddrPS.f_gz_error) fc None m' (seg_rom PS)
              /\ INVR m' st (dsx d sy1 er1) LBL fc (gerr g er1) (acc ++ bytes)
              /\ GzReadErrStepP.RES_MSG m' (LB ++ LBL) spk tp (Lof (dsx d sy1 er1) LBL) p (gerr g er1) (wz M)
                   (Some (strerr er1))) ms.
  Proof using H_BSTORE H_CALLEE H_ENTRY H_READ H_STORE H_STRERR.
    intros acc g d st LBL fc m ms r bytes sy1 er1 (INV & RH & BF & PO & BA) HL0 HC MMS LR RN HNOK.
    pose proof H_ENTRY as (Hp & Hplo & Himg & Hlosp & Hsp & Hlen & Hb & Hbe & BSt & BX & BLc & BC & BE & HF & HD1 &
                           HD2 & HD3 & HD4 & BSTK & HTK & HBB).
    unfold GzReadM.GZ_RD_LEN_MAX in Hlen.
    pose proof spk_val as SV.
    set (got := Z.of_nat (length acc)) in *.
    set (lenl := len - got) in *.
    assert (G0 : 0 <= got) by (unfold got; lia).
    destruct (inv_mem m st d LBL fc g INV) as (MI & RHP & LRL & STK).
    assert (TK0 : DState.d_alloc_n d + 0 < 2^31).
    { apply (inv_tick m st d LBL fc g 0 INV HTK). unfold GzReadPW2.GZFETCH_TICKS_W. lia. }
    assert (HPRE : GzZrC0.ZCPRE 48 0 m st d LB LBL (wz 0) spk tp fc lo B).
    { apply (inv_pre m st d LBL fc g 48 0 (wz 0) INV); [lia| unfold TrampSysStmt.READ_DEPTH in HD4; lia| lia|
        exact TK0| reflexivity]. }
    pose proof HPRE as [DP XP].
    destruct DP as (RH0 & LR0 & ND & RA & SPB & SYS & ERR & SCH & AT & BRK).
    destruct SYS as (SC0 & _ & LO48 & _ & SE48 & TP164).
    destruct ERR as (EC0 & EF48 & ESE).
    destruct XP as (ETP & _).
    destruct HC as (HAV & HEA & HNL & HSZ & HCP).
    pose proof RH as (REP & IH & (RHI & MOK) & RDW & RCP & RF2 & REA).
    assert (AV0 : gz_avail_in g = 0) by exact (RCP HCP).
    assert (EF0 : gz_eof g = 0) by (destruct (Z.eq_dec (gz_eof g) 0); [assumption| exfalso; apply HEA; split; assumption]).
    pose proof RHI as (_ & _ & _ & _ & _ & RAV & _ & _ & _ & _ & _ & _ & _ & _ & RSZM & _).
    rewrite Z.min_l in HSZ by lia.
    destruct (rhnd_view m st d LBL g RH RHP AT HCP) as (pa & ma & ia & oa & nx & rs & fn & ni & no & ao & pad1 & pad2 &
      zr1 & zr2 & HV & CV & L1 & L2 & L3 & L4 & REB).
    pose proof (zs_cur_head m (p + 136) _ _ _ _ zr1 zr2 L3 L4 CV) as ZP.
    destruct MMS as (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x25 & x26 & x27 & t3 & t4 &
      t5 & t6 & EMS).
    subst ms.
    assert (HSTX : forall a, p <= a < p + 248 ->
              ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a).
    { intros a Ha. rewrite ETP. apply (GzCallConcP.gzc_heap_apart_xsys st _ m a RHP).
      apply GzReadLoopInv1bP.rl1_in_blks_app_l. exact (GzReadLoopInv1bP.rl1_state_listed LB p m d LBL g RH a Ha). }
    assert (ERL : bv_unsigned tp + -160 <= lo).
    { assert (T1 : GzCallP.gz_tsys GzCallConcP.gzc_SYS_B (wz GzCallConcP.gzc_RATP) (bv_unsigned tp + -161))
        by (right; rewrite <- ETP; lia).
      pose proof (GzCallConcP.gzc_tsys_below _ T1). lia. }
    assert (ERS : bv_unsigned tp + -160 <= p \/ p + 248 <= bv_unsigned tp + -164).
    { pose proof (ivl_apart p 248 (bv_unsigned tp + -164) (bv_unsigned tp + -160) ltac:(lia) ltac:(lia)
                    ltac:(intros x Hx Hx2; apply (HSTX x Hx); right; left; lia)). lia. }
    rewrite HAV in HV.
    eapply evt_cut.
    { refine (GzReadSegGP.grmg_to_copy_ok p lo (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g)
               (gz_how g) (gz_start g) (gz_level g) (gz_strategy g) rs 0 ma (le4 (wz fn))
               (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) (w8at zr1 4) (w8at zr2 4)
               (firstn 4 zr1) (firstn 4 zr2) Hp _ Himg
               (GzReadBridgeP.pad0_of pad1 (gz_junk g) (gz_again g) pad2) lenl (b + got) got
               (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_eof g) (gz_past g) (gz_skip g) (gz_err g)
               (gz_avail_in g) (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no)
               (pick (gz_has_def g) (gz_avail_out g) ao) (wz (DslZlibS.zt_errno (DState.d_t d)))
               ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 F' fc m HV ZP
               (or_introl EF0) HCP _ _ _ _ EC0 TP164 ERL ERS MI).
      1: (unfold GzReadSegP.GZ_STATE_SIZE; lia).
      1: liaq.
      1: liaq.
      1: liaq.
      1: liaq. }
    intros ms1 (ra'' & a0' & a1' & m1' & EMS1 & HD1' & EC1 & MU1 & WM1 & MI1). subst ms1.
    pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr &
                       _).
    destruct Hr as (_ & _ & _ & HFD & _). unfold gz_s32 in HFD.
    destruct RF2 as (RF2a & WF0 & ER0).
    assert (K1 : forall a, 0 <= a < 2^64 -> ~ (p <= a < p + 248) ->
              ~ (bv_unsigned tp + -164 <= a < bv_unsigned tp + -160) -> m1' (wa a) = m (wa a)).
    { intros a H0 Ha Hb2. apply MU1. rewrite (GzReadLoopInv1bP.rl1_wa_val a H0). cbn [outside].
      split; [liaq|]. split; [exact Hb2| exact I]. }
    pose proof STK as (STK0 & STK1 & _).
    eapply evt_cut.
    { eapply loop_all with (mb := m) (st := st) (d := d) (LBL := LBL) (fc := fc) (F0 := F') (lenl := lenl) (got := got)
        (hmode := gz_mode g) (hfd := gz_fd g) (hpath := pa) (hsize := gz_size g) (hwant := gz_want g) (hinp := ia)
        (houtp := oa) (hdirect := gz_direct g) (hhow := gz_how g) (hstart := gz_start g) (hlevel := gz_level g)
        (hstrategy := gz_strategy g) (hreset := rs) (hseek := 0) (hmsg := ma) (hpad1 := le4 (wz fn))
        (hp0 := GzReadSegGP.pad0_ag 0 (GzReadBridgeP.pad0_of pad1 (gz_junk g) (gz_again g) pad2)) (hhave := 0)
        (hnxt := if gz_next_live g then oa + gz_next g else nx) (hpos := gz_pos g) (heof := gz_eof g)
        (hpast := gz_past g) (hskip := gz_skip g) (herr := gz_err g) (s := DslZlibS.zt_sys (DState.d_t d)).
      - exact HPRE.
      - liaq.
      - exact HFD.
      - exact HSTX.
      - exists m1', ra'', t0, t1, t2, a0', a1', a2, a3, a4, a5, a6, a7, t3, t4, t5, t6. split; [reflexivity|].
        split; [exact HD1'|]. split.
        { apply (sys_cells_keep m m1' _ SC0 WM1). intros a Ha. apply K1.
          - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. liaq.
          - intros Hs. apply (HSTX a Hs). left. exact Ha.
          - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. liaq. }
        split; [exact EC1|]. split; [liaq|]. split; [cbn; liaq|]. split.
        { destruct BF as (_ & (junk & BJ) & _). exists junk. cbn [length map]. rewrite Z.sub_0_r.
          apply rw_cells_cb0. apply (rw_cells_local PS m m1' _ _ BJ). intros a Ha.
          cbn [cells_size csize Nat.add] in Ha. rewrite Nat.add_0_r in Ha.
          assert (IB : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; clear - Ha HL0 G0; lia).
          apply K1; [clear - Ha Hb Hbe HL0 G0; lia| exact (BSt a IB)|].
          intros Hx. apply (BX a IB). right. left. clear - Hx; lia. }
        split; [exact WM1|]. split; [exact MI1|]. split.
        { apply (stk_keep PS m m1' lo _ STK). intros a Ha. apply K1; clear - Ha STK0 STK1 Hplo ERL; lia. }
        split.
        { intros x H1 H2 H3 H4. apply MU1. cbn [outside]. split; [| split; [| exact I]].
          - unfold fS in H1. apply andb_false_iff in H1.
            destruct H1 as [H1|H1]; [apply Z.leb_gt in H1| apply Z.ltb_ge in H1]; liaq.
          - intros Hx. apply H4. right. liaq. }
        intros a Ha. apply MU1. rewrite (GzReadLoopInv1bP.rl1_wa_val a) by liaq. cbn [outside].
        split; [liaq|]. split; [liaq| exact I].
      - exact WF0. }
    intros ms2 HLE. rewrite LR in HLE.
    destruct HLE as (mE & t0e & t1e & t2e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & EMSE &
                     (HDE & SCE & ECE & ERE & ACLE & (junkE & BUFE) & WME & MIE & STKE & CHE & CKE) & RFULL).
    subst ms2.
    destruct (load_run_keep _ _ _ _ _ _ _ _ _ _ LR ltac:(cbn; lia)) as (SZK & NOK & WFK).
    assert (F2G : forall g1, gz_fd g1 = gz_fd g -> GzReadPW2.rd_f2s g1 (dsx d sy1 er1)).
    { intros g1 Efd. split; [| split; [exact (WFK WF0)| cbn; lia]].
      intros Hd. change (DslZlibS.zt_sys (DState.d_t (dsx d sy1 er1))) with sy1 in *. rewrite SZK.
      apply RF2a. intros Hn. apply Hd. rewrite Efd. exact (NOK Hn). }
    rewrite HAV in REB.
    assert (L16 : (12 <= length (GzReadBridgeP.pad0_of pad1 (gz_junk g) (gz_again g) pad2))%nat).
    { unfold GzReadBridgeP.pad0_of. rewrite !length_app, L1, L2, !length_le4. lia. }
     
    pose proof (load_run_neg _ _ _ _ _ _ _ _ _ _ LR ltac:(cbn; lia) RN) as RM1.
    pose proof (load_run_errc _ _ _ _ _ _ _ _ _ _ LR ltac:(cbn; lia) RN) as ERC.
    subst r. cbn [Z.gtb Z.compare].
    assert (E11 : er1 <> 11 \/ Z.of_nat (length bytes) = 0).
    { destruct (Z.eq_dec er1 11) as [E|E]; [right| left; exact E].
      destruct bytes as [|b0 bt]; [reflexivity| exfalso; apply HNOK; split; [exact E| discriminate]]. }
    assert (LL : lenl < 2^31) by (clear - Hlen G0; unfold lenl; lia).
    assert (BLL : 0 <= Z.of_nat (length bytes) < 2^31) by (clear - ACLE LL; lia).
    eapply evt_cut.
    { exact (GzReadSegGP.grc_err_ok p lo (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g)
               (gz_how g) (gz_start g) (gz_level g) (gz_strategy g) rs 0 ma (le4 (wz fn)) Hp
               ltac:(unfold GzReadSegP.GZ_STATE_SIZE; clear - Hplo; lia) Himg
               (GzReadBridgeP.pad0_of pad1 (gz_junk g) (gz_again g) pad2) lenl (b + got) got (Z.of_nat (length bytes))
               er1 (bv_unsigned tp + -164) 0 (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_eof g)
               (gz_past g) (gz_skip g) (gz_err g) sp gp tp t0e t1e t2e a1e a2e a3e a4e a5e a6e a7e t3e t4e t5e t6e F'
               fc mE HDE L16 ECE ltac:(unfold GzReadSegP.GZ_STATE_SIZE; clear - ERS; lia) ERC E11 BLL MIE). }
    intros ms3 (a1f & mF & EMS3 & HDF & MUF & WMF & MIF). subst ms3.
    destruct (end_keep m mE mF sy1 er1 got bytes junkE HSTX ERS TP164 G0 SCE ECE STKE WME CHE CKE ACLE BUFE MUF WMF)
      as (SCF & ECF & STKF & WMmF & CHF & CKF & BUFF).
     
    set (ag := if er1 =? 11 then 1 else 0).
    assert (GE : gerr g er1 = gz_set_eof 0 (gz_set_again ag g)).
    { unfold gerr, ag, SysState.EAGAIN. destruct (er1 =? 11).
      - exact (again_eof_swap g EF0).
      - symmetry. exact (eof_noop g 0 EF0). }
    assert (PI : PGRPINV mF st (dsx d sy1 er1) LBL fc (gz_set_eof 0 (gz_set_again ag g)) acc bytes).
    { refine (pgrp_build m mF st d LBL fc g (gz_set_eof 0 (gz_set_again ag g)) acc bytes sy1 er1 junkE INV RH BA BF
                PO eq_refl eq_refl
                (REB mF ag 0 ltac:(unfold ag; destruct (er1 =? 11); [right| left]; reflexivity) (or_introl eq_refl)
                   _ CKF WMmF) (F2G _ eq_refl) WMmF MIF STKF CHF SCF ECF _ BUFF).
        2: liaq.
      rewrite pad0_ag_of in HDF by exact L1. rewrite EF0 in HDF. exact HDF. }
    rewrite <- GE in PI.
    destruct PI as (INVF & RHF & BFF & POF & BAF).
    assert (INVRF : INVR mF st (dsx d sy1 er1) LBL fc (gerr g er1) (acc ++ bytes)).
    { refine (conj INVF (conj RHF (conj BFF (conj _ BAF)))).
      destruct POF as (P1 & P2). split; [exact P1|]. rewrite length_app, Nat2Z.inj_add. clear - P2; lia. }
     
    destruct (inv_mem mF st (dsx d sy1 er1) LBL fc (gerr g er1) INVF) as (_ & RHPF & _ & _).
    assert (CPRE : GzZrC0.ZCPRE 0 0 mF st (dsx d sy1 er1) LB LBL (wz GzReadSegGP.PC_GRC_STRERR_RET) spk tp fc lo B).
    { apply (inv_pre mF st (dsx d sy1 er1) LBL fc (gerr g er1) 0 0 _ INVF); [lia| unfold TrampSysStmt.READ_DEPTH in HD4; lia|
        lia| | vm_compute; reflexivity].
      apply (inv_tick mF st (dsx d sy1 er1) LBL fc (gerr g er1) 0 INVF HTK). unfold GzReadPW2.GZFETCH_TICKS_W. lia. }
    eapply evt_cut.
    { rewrite gav_strerror_val.
      exact (H_STRERR (wz GzReadSegGP.PC_GRC_STRERR_RET) spk gp tp t0e t1e t2e (wz p) (wz lenl) (wz er1) a1f a2e a3e a4e
               a5e a6e a7e (wz (b + got)) (wz got) (wz (bv_unsigned tp + -164)) (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
               (wz (Z.of_nat (length bytes))) (wz lenl) (wz lenl) t3e t4e t5e t6e F' fc mF st (dsx d sy1 er1) LB LBL er1
               lo B eq_refl ltac:(clear - ERC; lia) CPRE). }
    intros ms4 (a0s & a1s & a2s & EMS4 & _ & RO). subst ms4. rewrite ret_pc_strerr.
     
    rewrite <- (Z_to_bv_bv_unsigned a0s).
    eapply evt_cut.
    { exact (GzReadSegGP.grc_err_strerr_ok p lo Hp ltac:(unfold GzReadSegP.GZ_STATE_SIZE; clear - Hplo; lia) Himg
               (bv_unsigned a0s) (wz GzReadSegGP.PC_GRC_STRERR_RET) spk gp tp t0e t1e t2e (wz p) (wz lenl) a1s a2s a3e
               a4e a5e a6e a7e (wz (b + got)) (wz got) (wz (bv_unsigned tp + -164)) (wz (-1)) (wz 1) (wz 4294967295)
               (wz 11) (wz (Z.of_nat (length bytes))) (wz lenl) (wz lenl) t3e t4e t5e t6e F' fc mF). }
    intros ms5 EMS5. cbv beta in EMS5. subst ms5. apply evt_done.
    exists mF, (bv_unsigned a0s), F', t0e, t1e, t2e, a3e, a4e, a5e, a6e, a7e, t3e, t4e, t5e, t6e.
    split; [rewrite gav_gzerror_val; reflexivity|]. split; [exact INVRF|].
    exact (res_msg_of_ro mF st (dsx d sy1 er1) LBL (gerr g er1) (bv_unsigned a0s) (strerr er1) RO RHF RHPF).
  Qed.

   
  Lemma zlift_pure : forall {A : Type} (mm : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d : DS) (a : A)
      (s' : SysState.sysS) (e' : Z) (st : PState) (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    mm (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)
      = Prog.MRet (a, ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' []) ->
    evt PS (Q (a, dsx d s' e') st) ms ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 mm d) st Q ms.
  Proof using.
    intros A mm d a s' e' st Q ms E H.
    apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free PS A ZHooksD.G0 mm d a _ st Q ms E)).
    cbn [ZHooksS.gs_log rev ZHooksD.replayD].
    change (implM PS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit
              (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' [])))
              (fun _ => DslMonad.retD a) d) st Q ms).
    apply ZcLift.implMD_modify_l. exact H.
  Qed.

   
  Lemma copyd_ok_case : forall {Bt : Type} (K : (Z * list Z * gzst) -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS Bt)
      (Q : Bt * DS -> PState -> machine_state -> Prop) (n2 j2 : Z) (own2 : (Z * list Z * gzst) -> list N)
      (R2 : (Z * list Z * gzst) -> Bt -> list N -> Prop),
    (forall r1, GzReadRun.gz_rhinvE (snd r1) /\ GzReadRun.gz_rdW (snd r1) ->
       GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (K r1) (own2 r1) (R2 r1)) ->
    (forall r1, GzRunFacts.gz_lfr ZHooksD.G0 (K r1)) ->
    forall (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem) (ms : machine_state),
    (forall rc1 bytes g1 d1 st1 LBL1 fc1 m' ms1 gh1,
       GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS ZHooksD.G0) g (len - Z.of_nat (length acc)) (ZHooksS.gs0 d)
         = Prog.MRet ((rc1, bytes, g1), gh1) ->
       DState.d_alloc_n d1 = ZHooksS.gs_tick gh1 -> DState.d_sched32 d1 = ZHooksS.gs_sched32 gh1 ->
       DState.d_cfg d1 = ZHooksS.gs_cfg gh1 -> DslZlibS.zt_sys (DState.d_t d1) = ZHooksS.gs_sys gh1 ->
       DslZlibS.zt_errno (DState.d_t d1) = ZHooksS.gs_errno gh1 ->
       PGRPINV m' st1 d1 LBL1 fc1 g1 acc bytes ->
       GzReadLoopInvP.PGRPMS sp gp tp p ms1 (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc))
         (Z.of_nat (length acc)) (Z.of_nat (length bytes)) rc1 m' fc1 ->
       GzReadLoopInvP.TICKB d0 (K (rc1, bytes, g1)) d1 ->
       implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (rc1, bytes, g1)) d1) st1 Q ms1) ->
    forall (r : Z) (bytes : list Z) (sy1 : SysState.sysS) (er1 : Z),
    INVR m st d LBL fc g acc -> 0 < len - Z.of_nat (length acc) ->
    GzReadLoopInvP.C_COPYD (len - Z.of_nat (length acc)) g ->
    GzReadLoopInvP.MAINMS sp gp tp p ms (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc))
      (Z.of_nat (length acc)) m fc ->
    GzReadLoopInvP.TICKB d0 (fun hk => ZIface.sbind (GzReadM.gz_load_m strerr gzerr hk g (len - Z.of_nat (length acc)))
                                         (fun r0 => K r0 hk)) d ->
    GzLoadKitP.load_run (S (Z.to_nat (len - Z.of_nat (length acc)))) (gz_fd g) (len - Z.of_nat (length acc)) []
      (DslZlibS.zt_sys (DState.d_t d)) 0 = (r, bytes, sy1, er1) ->
    (0 <= r \/ (er1 = SysState.EAGAIN /\ bytes <> [])) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzReadM.gz_load_m strerr gzerr hk g (len - Z.of_nat (length acc)))
                             (fun r0 => K r0 hk)) d) st Q ms.
  Proof using H_BSTORE H_CALLEE H_ENTRY H_READ H_STORE.
    intros Bt K Q n2 j2 own2 R2 HRUN HLFR acc g d st LBL fc m ms HK r bytes sy1 er1 INVR0 HL0 HC MMS TB LR HOK.
    pose proof (copyd_mach_ok acc g d st LBL fc m ms r bytes sy1 er1 INVR0 HL0 HC MMS LR HOK) as MACH.
    pose proof INVR0 as (_ & (_ & _ & (RHI0 & MOK0) & RDW0 & _) & _).
    pose proof HC as (_ & HEA & _ & _ & HCP).
    destruct INVR0 as (_ & (_ & _ & _ & _ & RCP0 & (_ & WF0 & _) & _) & _).
    assert (EF0 : gz_eof g = 0).
    { destruct (Z.eq_dec (gz_eof g) 0); [assumption| exfalso; apply HEA; split; [assumption| exact (RCP0 HCP)]]. }
     
    assert (GRD : GzReadRun.gz_rhinvE (gok g r) /\ GzReadRun.gz_rdW (gok g r)).
    { unfold gok. destruct (Z.lt_trichotomy r 0) as [RN|[RZ|RP]].
      - rewrite (proj2 (Z.eqb_neq r 0) ltac:(lia)), (proj2 (Z.ltb_lt r 0) RN), (again_eof_swap g EF0).
        exact (conj (conj (rhinv_ae g 1 0 RHI0 (or_intror eq_refl) (or_introl eq_refl)) MOK0) RDW0).
      - subst r. cbn [Z.eqb].
        exact (conj (conj (rhinv_ae g 0 1 RHI0 (or_introl eq_refl) (or_intror eq_refl)) MOK0) RDW0).
      - rewrite (proj2 (Z.eqb_neq r 0) ltac:(lia)), (proj2 (Z.ltb_ge r 0) ltac:(lia)), <- (eof_noop g 0 EF0).
        exact (conj (conj (rhinv_ae g 0 0 RHI0 (or_introl eq_refl) (or_introl eq_refl)) MOK0) RDW0). }
    destruct (load_run_keep _ _ _ _ _ _ _ _ _ _ LR ltac:(cbn; lia)) as (_ & _ & WFK).
    set (a1 := (0, bytes, gok g r)).
    assert (E1 : GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS ZHooksD.G0) g (len - Z.of_nat (length acc))
                   (ZHooksS.gs0 d)
                 = Prog.MRet (a1, ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 [])).
    { change (ZHooksS.gs0 d) with (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
                                     (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) []).
      unfold a1, gok. destruct (Z.lt_trichotomy r 0) as [RN|[RZ|RP]].
      - destruct HOK as [HOK|(EAG & BNE)]; [lia|].
        rewrite (GzLoadKitP.gz_load_m_run_again strerr gzerr ZHooksD.G0 g _ _ _ _ _ _ _ r bytes sy1 er1 LR RN EAG BNE).
        rewrite (proj2 (Z.eqb_neq r 0) ltac:(lia)), (proj2 (Z.ltb_lt r 0) RN). reflexivity.
      - subst r. rewrite (GzLoadKitP.gz_load_m_run_eof strerr gzerr ZHooksD.G0 g _ _ _ _ _ _ _ 0 bytes sy1 er1 LR eq_refl).
        reflexivity.
      - rewrite (GzLoadKitP.gz_load_m_run_ok strerr gzerr ZHooksD.G0 g _ _ _ _ _ _ _ r bytes sy1 er1 LR RP).
        rewrite (proj2 (Z.eqb_neq r 0) ltac:(lia)), (proj2 (Z.ltb_ge r 0) ltac:(lia)). reflexivity. }
    destruct (HRUN a1 GRD (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 [])
                (WFK WF0)) as (a2 & gh' & es & EK & LOG & SCH & CFG & _).
     
    assert (TBK : GzReadLoopInvP.TICKB d0 (K a1) (dsx d sy1 er1)).
    { destruct TB as (r0 & gh0 & E0 & T0). exists r0, gh0. split; [| exact T0].
      cbv beta in E0. unfold ZIface.sbind in E0. rewrite E1 in E0. exact E0. }
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log] in SCH, CFG, LOG.
    refine (ZliftSKitP.zliftS_seq raw_malloc raw_free PS _ _ ZHooksD.G0
              (fun hk => GzReadM.gz_load_m strerr gzerr hk g (len - Z.of_nat (length acc))) K d a1
              (DState.d_alloc_n d) sy1 er1 [] a2 (ZHooksS.gs_tick gh') (ZHooksS.gs_sys gh') (ZHooksS.gs_errno gh')
              (ZHooksS.gs_log gh') st
              (fun res st' ms' => st' = st /\ snd res = dsx d sy1 er1 /\
                 exists m', PGRPINV m' st (dsx d sy1 er1) LBL fc (gok g r) acc bytes
                   /\ GzReadLoopInvP.PGRPMS sp gp tp p ms' (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc))
                        (Z.of_nat (length acc)) (Z.of_nat (length bytes)) 0 m' fc)
              Q ms E1 _ _ _).
    - intros l. pose proof (HLFR a1 _ a2 gh' EK l) as EL. unfold GzRunFacts.gs_app, ZHooksS.gs_with in EL.
      cbn [ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log app] in EL.
      rewrite SCH, CFG in EL. exact EL.
    - apply (zlift_pure _ d a1 sy1 er1 st _ ms E1).
      eapply evt_mono; [exact MACH|]. intros ms' (m' & PI & PM). split; [reflexivity|]. split; [reflexivity|].
      exists m'. exact (conj PI PM).
    - intros d1 st1 ms1 (Est & Ed & m' & PI & PM). cbn [snd] in Ed. subst st1 d1.
      exact (HK 0 bytes (gok g r) (dsx d sy1 er1) st LBL fc m' ms1 _ E1 eq_refl eq_refl eq_refl eq_refl eq_refl PI PM TBK).
  Qed.

  

  Lemma zlift_prefix : forall {A : Type} (mm m2 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d : DS)
      (s' : SysState.sysS) (e' : Z) (st : PState) (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    mm (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m2 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 (dsx d s' e')) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m2 (dsx d s' e')) st Q ms ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 mm d) st Q ms.
  Proof using.
    intros A mm m2 d s' e' st Q ms E H. unfold ZHooksS.zliftS in *.
    apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E.
    revert H. destruct (m2 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 (dsx d s' e'))) as [[a gF]| | | ]; intros H;
      try exact H.
    exact (ZliftSKitP.replayD_zexit raw_malloc raw_free PS (rev (ZHooksS.gs_log gF)) a
             (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' []) gF d st Q ms H).
  Qed.

  

  Lemma copyd_err_case : forall {Bt : Type} (K : (Z * list Z * gzst) -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS Bt)
      (Q : Bt * DS -> PState -> machine_state -> Prop) (n2 j2 : Z) (own2 : (Z * list Z * gzst) -> list N)
      (R2 : (Z * list Z * gzst) -> Bt -> list N -> Prop),
    (forall r1, GzReadRun.gz_rhinvE (snd r1) /\ GzReadRun.gz_rdW (snd r1) ->
       GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (K r1) (own2 r1) (R2 r1)) ->
    (forall r1, GzRunFacts.gz_lfr ZHooksD.G0 (K r1)) ->
    n2 <= 2^31 ->
    forall (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem) (ms : machine_state),
    (forall rc1 bytes g1 d1 st1 LBL1 fc1 m' ms1 gh1,
       GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS ZHooksD.G0) g (len - Z.of_nat (length acc)) (ZHooksS.gs0 d)
         = Prog.MRet ((rc1, bytes, g1), gh1) ->
       DState.d_alloc_n d1 = ZHooksS.gs_tick gh1 -> DState.d_sched32 d1 = ZHooksS.gs_sched32 gh1 ->
       DState.d_cfg d1 = ZHooksS.gs_cfg gh1 -> DslZlibS.zt_sys (DState.d_t d1) = ZHooksS.gs_sys gh1 ->
       DslZlibS.zt_errno (DState.d_t d1) = ZHooksS.gs_errno gh1 ->
       PGRPINV m' st1 d1 LBL1 fc1 g1 acc bytes ->
       GzReadLoopInvP.PGRPMS sp gp tp p ms1 (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc))
         (Z.of_nat (length acc)) (Z.of_nat (length bytes)) rc1 m' fc1 ->
       GzReadLoopInvP.TICKB d0 (K (rc1, bytes, g1)) d1 ->
       implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (rc1, bytes, g1)) d1) st1 Q ms1) ->
    forall (r : Z) (bytes : list Z) (sy1 : SysState.sysS) (er1 : Z),
    INVR m st d LBL fc g acc -> 0 < len - Z.of_nat (length acc) ->
    GzReadLoopInvP.C_COPYD (len - Z.of_nat (length acc)) g ->
    GzReadLoopInvP.MAINMS sp gp tp p ms (len - Z.of_nat (length acc)) (b + Z.of_nat (length acc))
      (Z.of_nat (length acc)) m fc ->
    GzReadLoopInvP.TICKB d0 (fun hk => ZIface.sbind (GzReadM.gz_load_m strerr gzerr hk g (len - Z.of_nat (length acc)))
                                         (fun r0 => K r0 hk)) d ->
    GzLoadKitP.load_run (S (Z.to_nat (len - Z.of_nat (length acc)))) (gz_fd g) (len - Z.of_nat (length acc)) []
      (DslZlibS.zt_sys (DState.d_t d)) 0 = (r, bytes, sy1, er1) ->
    r < 0 -> ~ (er1 = SysState.EAGAIN /\ bytes <> []) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzReadM.gz_load_m strerr gzerr hk g (len - Z.of_nat (length acc)))
                             (fun r0 => K r0 hk)) d) st Q ms.
  Proof using H_BAPART H_BSTORE H_BUFKEEP H_CALLEE H_ENTRY H_GZERR H_READ H_STORE H_STRERR.
    intros Bt K Q n2 j2 own2 R2 HRUN HLFR HN2 acc g d st LBL fc m ms HK r bytes sy1 er1 INVR0 HL0 HC MMS TB LR RN HNOK.
    pose proof (copyd_mach_err acc g d st LBL fc m ms r bytes sy1 er1 INVR0 HL0 HC MMS LR RN HNOK) as MACH.
    pose proof INVR0 as (_ & _ & _ & PO0 & _).
    pose proof H_ENTRY as (Hp & Hplo & Hlo_img & Hlosp & Hsp & _).
    set (K' := fun g1 hk => K (-1, bytes, g1) hk).
    set (m2 := fun hk => ZIface.sbind (GzErrorS.gz_error_h hk (gerr g er1) ZIface.Z_ERRNO (Some (strerr er1)))
                           (fun g1 => K' g1 hk)).
     
    assert (EL : GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS ZHooksD.G0) g (len - Z.of_nat (length acc))
                   (ZHooksS.gs0 d)
                 = ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) (gerr g er1) ZIface.Z_ERRNO
                                   (Some (strerr er1))) (fun g2 => ZIface.sret (-1, bytes, g2))
                     (ZHooksS.gs0 (dsx d sy1 er1))).
    { change (ZHooksS.gs0 d) with (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
                                     (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) []).
      unfold gerr. destruct (Z.eq_dec er1 SysState.EAGAIN) as [EA|EA].
      - assert (BN : bytes = []) by (destruct bytes; [reflexivity| exfalso; apply HNOK; split; [exact EA| discriminate]]).
        rewrite (proj2 (Z.eqb_eq er1 SysState.EAGAIN) EA).
        exact (GzLoadKitP.gz_load_m_run_again_err strerr gzerr ZHooksD.G0 g _ _ _ _ _ _ _ r bytes sy1 er1 LR RN EA BN).
      - rewrite (proj2 (Z.eqb_neq er1 SysState.EAGAIN) EA).
        exact (GzLoadKitP.gz_load_m_run_err strerr gzerr ZHooksD.G0 g _ _ _ _ _ _ _ r bytes sy1 er1 LR RN EA). }
     
    assert (E : (fun hk => ZIface.sbind (GzReadM.gz_load_m strerr gzerr hk g (len - Z.of_nat (length acc)))
                             (fun r0 => K r0 hk)) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)
                = m2 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 (dsx d sy1 er1))).
    { cbv beta. unfold ZIface.sbind at 1.
       
      pose proof INVR0 as (_ & (_ & _ & (RHI0 & MOK0) & _ & _ & (_ & WF0 & _) & _) & _).
      destruct (load_run_keep _ _ _ _ _ _ _ _ _ _ LR ltac:(cbn; lia)) as (_ & _ & WFK).
      assert (RL1 : GzRunFacts.gz_runL 1 1 ZHooksD.G0
                      (fun hk => GzErrorS.gz_error_h hk (gerr g er1) ZIface.Z_ERRNO (Some (strerr er1)))
                      (gz_blks (gerr g er1))
                      (fun g1 kept => Permutation (gz_blks g1) kept /\
                         exists alloc, g1 = gz_error_m (gerr g er1) ZIface.Z_ERRNO (Some (strerr er1)) alloc)).
      { apply GzErrorRun.gz_error_runL; [| apply Permutation_refl |].
        - intros HM. unfold gerr in HM |- *. destruct (er1 =? SysState.EAGAIN); exact (MOK0 HM).
        - intros s Es b1. injection Es as <-.
          assert (HPATH : GzPathS.gz_path_ok (gerr g er1)).
          { unfold gerr. destruct (er1 =? SysState.EAGAIN); exact (GzReadM.gz_rhinv_path g RHI0). }
          exact (GzPutRunPf.msg_req_ok (gerr g er1) (strerr er1) b1 HPATH (strerr_len er1)). }
      destruct (RL1 (ZHooksS.gs0 (dsx d sy1 er1)) (WFK WF0)) as (g2 & gh2 & es2 & EG & _).
      rewrite EL. unfold m2, K', ZIface.sbind, ZIface.sret. rewrite EG. reflexivity. }
    apply (zlift_prefix _ m2 d sy1 er1 st Q ms E).
    eapply implM_evt; [exact MACH|].
    intros ms' (m' & M & F'' & t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & EMS & INVR1 & RES).
    subst ms'.
    assert (TBE : GzReadLoopInvP.TICKB d0 m2 (dsx d sy1 er1)).
    { destruct TB as (r0 & gh0 & E0 & T0). exists r0, gh0. split; [| exact T0]. rewrite <- E. exact E0. }
    refine (GzReadErrStepP.gz_read_err_stepP_m Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
              s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f H_ENTRY H_GZERR H_CALLEE H_BAPART H_BUFKEEP Bt K' Q n2 j2
              (fun g1 => own2 (-1, bytes, g1)) (fun g1 => R2 (-1, bytes, g1))
              (fun g1 H => HRUN (-1, bytes, g1) H) (fun g1 => HLFR (-1, bytes, g1))
              ZIface.Z_ERRNO (Some (strerr er1)) (acc ++ bytes) (gerr g er1) (dsx d sy1 er1) st LBL fc m'
              (wz GzReadSegGP.PC_GRC_GZERR_RET) t0 t1 t2 (wz p) (wz (len - Z.of_nat (length acc))) (wz p) (wz (-1))
              (wz M) a3 a4 a5 a6 a7 (wz (b + Z.of_nat (length acc))) (wz (Z.of_nat (length acc)))
              (wz (bv_unsigned tp + -164)) (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz (Z.of_nat (length bytes)))
              (wz (len - Z.of_nat (length acc))) (wz (len - Z.of_nat (length acc))) t3 t4 t5 t6 F'' INVR1
              ltac:(cbn; tauto) _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) RES HN2 TBE _).
    - apply GzReadLoopInv1bP.rl1_wa_val. lia.
    - intros alloc d2 st2 LBL2 fc2 m'' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F1 gh2 EGE
        L1 L2 L3 L4 L5 INVR2 TB2.
       
      assert (ELOAD : GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS ZHooksD.G0) g (len - Z.of_nat (length acc))
                        (ZHooksS.gs0 d)
                      = Prog.MRet ((-1, bytes, gz_error_m (gerr g er1) ZIface.Z_ERRNO (Some (strerr er1)) alloc), gh2)).
      { rewrite EL. unfold ZIface.sbind, ZIface.sret. rewrite EGE. reflexivity. }
      rewrite ret_pc_gzerr.
      eapply implM_evt.
      { exact (GzReadSegGP.grc_err_flag_ok p lo Hp ltac:(unfold GzReadSegP.GZ_STATE_SIZE; lia) Hlo_img
                 (wz GzReadSegGP.PC_GRC_GZERR_RET) spk gp tp t0' t1' t2' (wz p) (wz (len - Z.of_nat (length acc))) a0' a1'
                 a2' a3' a4' a5' a6' a7' (wz (b + Z.of_nat (length acc))) (wz (Z.of_nat (length acc)))
                 (wz (bv_unsigned tp + -164)) (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz (Z.of_nat (length bytes)))
                 (wz (len - Z.of_nat (length acc))) (wz (len - Z.of_nat (length acc))) t3' t4' t5' t6' F1 fc2 m''). }
      intros ms6 EMS6. cbv beta in EMS6. subst ms6.
      destruct INVR2 as (INV2 & RH2 & BF2 & PO2 & BA2).
      refine (HK (-1) bytes (gz_error_m (gerr g er1) ZIface.Z_ERRNO (Some (strerr er1)) alloc) d2 st2 LBL2 fc2 m''
                _ gh2 ELOAD L1 L2 L3 L4 L5 (conj INV2 (conj RH2 (conj BF2 (conj _ BA2)))) _ TB2).
      + destruct (GzErrorRun.gz_error_m_errmsg (gerr g er1) ZIface.Z_ERRNO (Some (strerr er1)) alloc)
          as (e0 & mm & Eg & _).
        rewrite Eg. unfold gerr. destruct (er1 =? SysState.EAGAIN); exact PO0.
      + exists F1, (wz GzReadSegGP.PC_GRC_GZERR_RET), t0', t1', t2', a1', a2', a3', a4', a5', a6', a7',
          (wz (bv_unsigned tp + -164)), (wz (len - Z.of_nat (length acc))), (wz (len - Z.of_nat (length acc))),
          t3', t4', t5', t6'. reflexivity.
  Qed.

   
  Theorem copyd_load_ok : @GzReadLoopInvP.COPYD_LOAD_stmt rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                            s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using H_BAPART H_BSTORE H_BUFKEEP H_CALLEE H_ENTRY H_GZERR H_READ H_STORE H_STRERR.
    unfold GzReadLoopInvP.COPYD_LOAD_stmt.
    intros Bt K Q n2 j2 own2 R2 HRUN HLFR HN2 acc g d st LBL fc m ms HK INVR0 HL0 HC MMS TB.
    pose proof H_ENTRY as (_ & _ & _ & _ & _ & Hlen & _).
    unfold GzReadM.GZ_RD_LEN_MAX in Hlen.
    rewrite (Z.min_l (len - Z.of_nat (length acc)) 4294967295) in HK, TB |- * by lia.
    destruct (GzLoadKitP.load_run (S (Z.to_nat (len - Z.of_nat (length acc)))) (gz_fd g) (len - Z.of_nat (length acc)) []
                (DslZlibS.zt_sys (DState.d_t d)) 0) as [[[r bytes] sy1] er1] eqn:LR.
    destruct (Z_lt_le_dec r 0) as [RN|RP].
    - destruct (Z.eq_dec er1 SysState.EAGAIN) as [EA|EA]; [destruct bytes as [|b0 bt]|].
      + exact (copyd_err_case K Q n2 j2 own2 R2 HRUN HLFR HN2 acc g d st LBL fc m ms HK r [] sy1 er1 INVR0 HL0 HC MMS TB
                 LR RN ltac:(intros (_ & H); exact (H eq_refl))).
      + assert (HOK : 0 <= r \/ (er1 = SysState.EAGAIN /\ b0 :: bt <> [])).
        { right. split; [exact EA| intros HB; discriminate HB]. }
        exact (copyd_ok_case K Q n2 j2 own2 R2 HRUN HLFR acc g d st LBL fc m ms HK r (b0 :: bt) sy1 er1 INVR0 HL0 HC MMS
                 TB LR HOK).
      + exact (copyd_err_case K Q n2 j2 own2 R2 HRUN HLFR HN2 acc g d st LBL fc m ms HK r bytes sy1 er1 INVR0 HL0 HC MMS
                 TB LR RN ltac:(intros (H & _); exact (EA H))).
    - exact (copyd_ok_case K Q n2 j2 own2 R2 HRUN HLFR acc g d st LBL fc m ms HK r bytes sy1 er1 INVR0 HL0 HC MMS TB LR
               (or_introl RP)).
  Qed.
End CopyD.
