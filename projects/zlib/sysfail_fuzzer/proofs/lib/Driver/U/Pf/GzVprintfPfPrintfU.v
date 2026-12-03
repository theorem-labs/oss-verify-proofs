(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt GzCallP GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzDpostSeqP SysCellsP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzKeepSeqP GzRpresFreshP GzCstoreP GzRheapApart GzZrC2b.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzVprintfSU StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_pop_arg F_printf_iface F_vsnprintf F_vsnprintf3L ArgsOkD F_snfile.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2 Printf_ref2s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzVprintfPhasesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfWalkUa2S GzVprintfWalkUa2 GzVprintfWalkUc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzAvailPfU GzErrorNullU.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).



Definition vsn9_stmtU : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list Printf_model.parg)
         (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells psegsUS m D [CB (Z.to_nat n) junk] ->
    bytes_at psegsUS m A (F_fmt_fp_lib.zb fmt) -> Forall (fun c => 0 <= c < 256) fmt ->
    Printf_model2.pass1_ok2 fmt = true ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.va_area m VA slots ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.ArgsOkD.args_okd D n m lo q slots args ->
    Printf_model2.printf_pieces2 fmt args = Some (ps, r) -> Printf_ref2s.star_args_ok fmt args ->
    Forall (fun a => match a with Printf_model.PA_g _ => False | _ => True end) args ->
    stk psegsUS m lo q -> (lo <= q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vsnprintf.VSN_DEPTH) ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.GLOBALS_TOP <= lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.ssp_cells m canary -> mem_inv psegsUS m -> frm0 fc ->
    (65536 <= A) -> (A + Prelim.zlength fmt <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.STATIC_SPLIT) ->
    (1 <= n) -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.GLOBALS_TOP <= D \/ (0 < D /\ D + n <= AddrUS.img_lo)) ->
    (D + n <= lo) -> (q <= 2^47) ->
    (q <= VA) -> (VA + 8 * Prelim.zlength slots <= 2^64) ->
    evt psegsUS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vsnprintf3L.vsnprintf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6
                   s7 s8 s9 s10 s11 F D n r (concat ps) junk lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_snfile.VSNPRINTF) fc None m (seg_rom psegsUS)).

 
Lemma pr_firstn_add : forall {A} n k (l : list A), firstn (n + k) l = firstn n l ++ firstn k (skipn n l).
Proof.
  induction n as [|n IH]; intros k l; [reflexivity|].
  destruct l as [|x l]; [destruct k; reflexivity | cbn [firstn skipn Nat.add app]; rewrite IH; reflexivity].
Qed.

Lemma pr_splice_len : forall (l src : list Z) off, 0 <= off -> (Z.to_nat off + length src <= length l)%nat ->
  length (gzv_splice l off src) = length l.
Proof.
  intros l src off H0 H. unfold gzv_splice. rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

 
Lemma pr_slice_pre : forall (l src : list Z) off lo hi, 0 <= lo <= hi -> hi <= off ->
  (Z.to_nat off <= length l)%nat -> gz_slice (gzv_splice l off src) lo hi = gz_slice l lo hi.
Proof.
  intros l src off lo hi Hl Hh Ho. unfold gz_slice, gzv_splice.
  set (pre := firstn (Z.to_nat off) l). set (post := src ++ skipn (Z.to_nat off + length src) l).
  assert (LP : length pre = Z.to_nat off) by (unfold pre; rewrite length_firstn; lia).
  rewrite skipn_app, firstn_app.
  assert (L2 : length (skipn (Z.to_nat lo) pre) = (Z.to_nat off - Z.to_nat lo)%nat) by (rewrite length_skipn; lia).
  rewrite L2.
  replace (Z.to_nat (hi - lo) - (Z.to_nat off - Z.to_nat lo))%nat with 0%nat by lia.
  rewrite firstn_O, app_nil_r.
  unfold pre. rewrite skipn_firstn_comm, firstn_firstn. f_equal. lia.
Qed.

 
Lemma pr_slice_src : forall (l src : list Z) off j, 0 <= off -> 0 <= j -> (Z.to_nat j <= length src)%nat ->
  (Z.to_nat off <= length l)%nat -> gz_slice (gzv_splice l off src) off (off + j) = firstn (Z.to_nat j) src.
Proof.
  intros l src off j H0 Hj Hs Ho. unfold gz_slice, gzv_splice.
  replace (off + j - off) with j by lia.
  assert (LF : length (firstn (Z.to_nat off) l) = Z.to_nat off) by (rewrite length_firstn; lia).
  rewrite skipn_app, LF, Nat.sub_diag, skipn_all2 by lia. cbn [app skipn].
  rewrite firstn_app. replace (Z.to_nat j - length src)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
  reflexivity.
Qed.

 
Lemma pr_slice_app : forall (l : list Z) a b c, 0 <= a <= b -> b <= c ->
  gz_slice l a c = gz_slice l a b ++ gz_slice l b c.
Proof.
  intros l a b c Hab Hbc. unfold gz_slice.
  replace (Z.to_nat (c - a)) with (Z.to_nat (b - a) + Z.to_nat (c - b))%nat by lia.
  rewrite pr_firstn_add, skipn_skipn. f_equal. f_equal. f_equal. lia.
Qed.

Lemma pr_Forall_firstn : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (firstn n l).
Proof.
  intros A P n l H. rewrite Forall_forall in *. intros x Hx. apply H.
  rewrite <- (firstn_skipn n l). apply in_or_app. left. exact Hx.
Qed.

Lemma pr_Forall_skipn : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n l H. rewrite Forall_forall in *. intros x Hx. apply H.
  rewrite <- (firstn_skipn n l). apply in_or_app. right. exact Hx.
Qed.

Lemma pr_splice_Forall : forall (P : Z -> Prop) (l src : list Z) off, Forall P l -> Forall P src ->
  Forall P (gzv_splice l off src).
Proof.
  intros P l src off Hl Hs. unfold gzv_splice.
  apply Forall_app. split; [apply pr_Forall_firstn; exact Hl|].
  apply Forall_app. split; [exact Hs | apply pr_Forall_skipn; exact Hl].
Qed.

 
Lemma pr_splice_nth_in : forall (l src : list Z) off i d, 0 <= off -> 0 <= i -> (Z.to_nat i < length src)%nat ->
  (Z.to_nat off <= length l)%nat -> nth (Z.to_nat (off + i)) (gzv_splice l off src) d = nth (Z.to_nat i) src d.
Proof.
  intros l src off i d H0 Hi Hs Ho. unfold gzv_splice.
  assert (LF : length (firstn (Z.to_nat off) l) = Z.to_nat off) by (rewrite length_firstn; lia).
  rewrite app_nth2 by lia. rewrite LF. rewrite app_nth1 by lia. f_equal. lia.
Qed.

Lemma pr_splice_nth_post : forall (l src : list Z) off j d, 0 <= off ->
  (Z.to_nat off + length src <= j)%nat -> (Z.to_nat off <= length l)%nat ->
  nth j (gzv_splice l off src) d = nth j l d.
Proof.
  intros l src off j d H0 Hj Ho. unfold gzv_splice.
  assert (LF : length (firstn (Z.to_nat off) l) = Z.to_nat off) by (rewrite length_firstn; lia).
  rewrite app_nth2 by lia. rewrite LF. rewrite app_nth2 by lia. rewrite nth_skipn. f_equal. lia.
Qed.



Lemma pr_bs2 : forall (s out : list Z) q av n r,
  0 <= q -> 0 <= av -> 1 <= n -> q + av + n <= Z.of_nat (length s) -> 0 <= r -> r = Z.of_nat (length out) ->
  let off := q + av in
  let kk := Z.min r (n - 1) in
  let bs2 := gzv_splice (gzv_splice s (off + n - 1) [0]) off (firstn (Z.to_nat kk) out ++ [0]) in
  length bs2 = length s
  /\ gz_slice bs2 q off = gz_slice s q off
  /\ (r < n -> gz_slice bs2 q (off + r) = gz_slice s q off ++ firstn (Z.to_nat r) out)
  /\ nth (Z.to_nat (off + n - 1)) bs2 0 = 0
  /\ (Forall (fun c => 0 <= c < 256) s -> Forall (fun c => 0 <= c < 256) out -> Forall (fun c => 0 <= c < 256) bs2).
Proof.
  intros s out q av n r Q0 A0 N1 LEN R0 RL off kk bs2.
  assert (K0 : 0 <= kk <= n - 1) by (unfold kk; lia).
  assert (KL : (Z.to_nat kk <= length out)%nat) by (unfold kk; lia).
  assert (LF : length (firstn (Z.to_nat kk) out) = Z.to_nat kk) by (rewrite length_firstn; lia).
  assert (L1 : length (gzv_splice s (off + n - 1) [0]) = length s)
    by (apply pr_splice_len; [unfold off; lia | cbn [length]; unfold off; lia]).
  assert (L2 : length bs2 = length s).
  { unfold bs2. rewrite pr_splice_len; [exact L1 | unfold off; lia |].
    rewrite length_app, LF, L1. cbn [length]. unfold off. lia. }
  split; [exact L2|].
  assert (S1 : gz_slice bs2 q off = gz_slice s q off).
  { unfold bs2. rewrite pr_slice_pre by (unfold off in *; rewrite ?L1; lia). apply pr_slice_pre; unfold off in *; lia. }
  split; [exact S1|].
  split.
  - intros RN. rewrite (pr_slice_app bs2 q off (off + r)) by (unfold off; lia). rewrite S1. f_equal.
    unfold bs2. rewrite pr_slice_src; [| unfold off; lia | lia | rewrite length_app, LF; cbn [length]; unfold kk; lia
                                     | rewrite L1; unfold off; lia].
    rewrite firstn_app, LF.
    replace (Z.to_nat r - Z.to_nat kk)%nat with 0%nat by (unfold kk; lia). rewrite firstn_O, app_nil_r.
    rewrite firstn_firstn. f_equal. unfold kk. lia.
  - split.
    + destruct (Z.eq_dec kk (n - 1)) as [E | E].
      * unfold bs2. replace (off + n - 1) with (off + kk) at 1 by lia.
        rewrite pr_splice_nth_in.
        -- rewrite app_nth2 by (rewrite LF; lia). rewrite LF. replace (Z.to_nat kk - Z.to_nat kk)%nat with 0%nat by lia.
           reflexivity.
        -- unfold off. lia.
        -- lia.
        -- rewrite length_app, LF. cbn [length]. lia.
        -- rewrite L1. unfold off. lia.
      * unfold bs2. rewrite pr_splice_nth_post.
        -- replace (Z.to_nat (off + n - 1)) with (Z.to_nat ((off + n - 1) + 0)) by (f_equal; lia).
           rewrite pr_splice_nth_in; [reflexivity | unfold off; lia | lia | cbn [length]; lia | unfold off; lia].
        -- unfold off. lia.
        -- rewrite length_app, LF. cbn [length]. unfold off. lia.
        -- rewrite L1. unfold off. lia.
    + intros BS BO. unfold bs2. apply pr_splice_Forall; [apply pr_splice_Forall; [exact BS | repeat constructor; lia] |].
      apply Forall_app. split; [apply pr_Forall_firstn; exact BO | repeat constructor; lia].
Qed.

 
Lemma pr_rebytes : forall (m : mem) A cs cs', rw_cells psegsUS m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells psegsUS m A cs'.
Proof.
  intros m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
Qed.

Lemma pr_rw_range : forall (m : mem) a cs i n, rw_cells psegsUS m a cs -> (i + n <= cells_size cs)%nat ->
  rw_cells psegsUS m (a + Z.of_nat i) [CB n (firstn n (skipn i (cells_bytes cs)))].
Proof.
  intros m a cs i n C H. pose proof C as [[Hw _] _].
  pose proof (cells_bytes_length cs Hw) as LB.
  set (bs := cells_bytes cs) in *.
  assert (C' : rw_cells psegsUS m a
                 ([CB i (firstn i bs)] ++ [CB n (firstn n (skipn i bs))] ++ [CB (cells_size cs - i - n) (skipn (i + n) bs)])).
  { apply (pr_rebytes m a cs); [exact C | |].
    - cbn [app cells_wf cell_wf]. rewrite !length_firstn, !length_skipn. repeat split; lia.
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. fold bs.
      replace (skipn (i + n) bs) with (skipn n (skipn i bs)) by (rewrite skipn_skipn; f_equal; lia).
      rewrite firstn_skipn. apply firstn_skipn. }
  apply rw_cells_app in C' as [_ C2]. apply rw_cells_app in C2 as [C3 _].
  cbn [cells_size csize] in C3. rewrite Nat.add_0_r in C3. exact C3.
Qed.

Lemma pr_rw_byte : forall (m : mem) a cs i, rw_cells psegsUS m a cs -> (i < cells_size cs)%nat ->
  rw_cells psegsUS m (a + Z.of_nat i) [CB 1 [nth i (cells_bytes cs) (Z_to_bv 8 0)]].
Proof.
  intros m a cs i C H. pose proof C as [[Hw _] _].
  pose proof (cells_bytes_length cs Hw) as LB.
  pose proof (pr_rw_range m a cs i 1 C ltac:(lia)) as R.
  replace (firstn 1 (skipn i (cells_bytes cs))) with [nth i (cells_bytes cs) (Z_to_bv 8 0)] in R; [exact R|].
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzAvailPfU.skipn_nth_cons (cells_bytes cs) i (Z_to_bv 8 0))
    by lia.
  reflexivity.
Qed.



Lemma pr_nth_last : forall (X J0 : list byte) (z d : byte) kk nn, length X = kk -> length J0 = nn -> (kk <= nn)%nat ->
  nth nn (X ++ [z] ++ skipn kk (skipn 1 (J0 ++ [z]))) d = z.
Proof.
  intros X J0 z d kk nn LX LJ Hk.
  destruct (Nat.eq_dec kk nn) as [E | NE].
  - rewrite app_nth2 by lia. replace (nn - length X)%nat with 0%nat by lia. reflexivity.
  - rewrite app_nth2 by lia. replace (nn - length X)%nat with (S (nn - kk - 1)) by lia. cbn [app nth].
    rewrite nth_skipn, nth_skipn. rewrite app_nth2 by lia. rewrite LJ.
    replace (1 + (kk + (nn - kk - 1)) - nn)%nat with 0%nat by lia.
    reflexivity.
Qed.

 
Definition pr_mix (lo hi : Z) (mA mB : mem) : mem :=
  fun x => if (lo <=? bv_unsigned x) && (bv_unsigned x <? hi) then mB x else mA x.

Lemma pr_mix_in : forall lo hi mA mB x, lo <= bv_unsigned x < hi -> pr_mix lo hi mA mB x = mB x.
Proof.
  intros lo hi mA mB x H. unfold pr_mix.
  replace ((lo <=? bv_unsigned x) && (bv_unsigned x <? hi)) with true; [reflexivity|].
  symmetry. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma pr_mix_out : forall lo hi mA mB x, ~ (lo <= bv_unsigned x < hi) -> pr_mix lo hi mA mB x = mA x.
Proof.
  intros lo hi mA mB x H. unfold pr_mix.
  replace ((lo <=? bv_unsigned x) && (bv_unsigned x <? hi)) with false; [reflexivity|].
  symmetry. apply andb_false_iff. destruct (Z_le_dec lo (bv_unsigned x)) as [H1 | H1].
  - right. apply Z.ltb_ge. lia.
  - left. apply Z.leb_gt. lia.
Qed.

Lemma pr_wview_ext : forall (m m' : mem) x, m x = m' x -> wview psegsUS m x = wview psegsUS m' x.
Proof. intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.

Lemma pr_mix_wmono : forall lo hi (m0 mA mB : mem), Frame.wmono psegsUS m0 mA -> Frame.wmono psegsUS m0 mB ->
  Frame.wmono psegsUS m0 (pr_mix lo hi mA mB).
Proof.
  intros lo hi m0 mA mB WA WB x Hx.
  destruct (Z_le_dec lo (bv_unsigned x)) as [H1 | H1]; [destruct (Z_lt_dec (bv_unsigned x) hi) as [H2 | H2]|].
  - rewrite (pr_wview_ext _ mB x (pr_mix_in lo hi mA mB x ltac:(lia))). exact (WB x Hx).
  - rewrite (pr_wview_ext _ mA x (pr_mix_out lo hi mA mB x ltac:(lia))). exact (WA x Hx).
  - rewrite (pr_wview_ext _ mA x (pr_mix_out lo hi mA mB x ltac:(lia))). exact (WA x Hx).
Qed.

Lemma pr_mix_wmono2 : forall lo hi (mA mB : mem), Frame.wmono psegsUS mA mB ->
  Frame.wmono psegsUS (pr_mix lo hi mA mB) mB.
Proof.
  intros lo hi mA mB W x Hx.
  destruct (Z_le_dec lo (bv_unsigned x)) as [H1 | H1]; [destruct (Z_lt_dec (bv_unsigned x) hi) as [H2 | H2]|].
  - rewrite (pr_wview_ext _ mB x (pr_mix_in lo hi mA mB x ltac:(lia))) in Hx. exact Hx.
  - rewrite (pr_wview_ext _ mA x (pr_mix_out lo hi mA mB x ltac:(lia))) in Hx. exact (W x Hx).
  - rewrite (pr_wview_ext _ mA x (pr_mix_out lo hi mA mB x ltac:(lia))) in Hx. exact (W x Hx).
Qed.

Lemma pr_mix_meminv : forall lo hi (mA mB : mem), mem_inv psegsUS mA -> mem_inv psegsUS mB ->
  mem_inv psegsUS (pr_mix lo hi mA mB).
Proof.
  intros lo hi mA mB IA IB a b E. unfold pr_mix in E.
  destruct ((lo <=? bv_unsigned a) && (bv_unsigned a <? hi)); [exact (IB a b E) | exact (IA a b E)].
Qed.

 
Lemma pr_vsn_nul : forall (m : mem) D n k (o : list Z) (J0 : list byte),
  rw_cells psegsUS m D [CB (Z.to_nat k) (F_fmt_fp_lib.zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0];
                        CB (Z.to_nat (n - 1 - k)) (skipn (Z.to_nat k) (skipn 1 (J0 ++ [Z_to_bv 8 0])))] ->
  0 <= k <= n - 1 -> (Z.to_nat k <= length o)%nat -> length J0 = Z.to_nat (n - 1) ->
  rw_cells psegsUS m (D + n - 1) [C1 (Z_to_bv 8 0)].
Proof.
  intros m D n k o J0 C Hk Ho HJ.
  pose proof (pr_rw_byte m D _ (Z.to_nat (n - 1)) C ltac:(cbn [cells_size csize]; lia)) as R.
  rewrite Z2Nat.id in R by lia.
  cbn [cells_bytes cbytes] in R. rewrite app_nil_r in R.
  rewrite (pr_nth_last _ J0 _ _ (Z.to_nat k) (Z.to_nat (n - 1))) in R.
  - replace (D + (n - 1)) with (D + n - 1) in R by lia.
    apply (pr_rebytes m _ _ _ R); [split; exact I | reflexivity].
  - unfold F_fmt_fp_lib.zb. rewrite length_map, length_firstn. lia.
  - exact HJ.
  - lia.
Qed.

 
Lemma pr_set_in_blks : forall g b s s', gz_in g = Some (b, s) -> gz_blks (gz_set_in (Some (b, s')) g) = gz_blks g.
Proof. intros g b s s' E. unfold gz_blks. cbn [gz_set_in gz_in gz_out gz_msg gz_strm gz_self]. rewrite E. reflexivity. Qed.

 
Definition pr_preU (g : gzst) (pa ma ia oa nx st jk hw ef rs fn : Z) (pad1 pad2 : list byte) : list cell :=
  [c4 (gz_have g); CB 4 pad1; c8 (if gz_next_live g then oa + gz_next g else nx); c8 (gz_pos g);
   c4 (gz_mode g); c4 (gz_fd g); c8 pa; c4 (gz_size g); c4 (gz_want g);
   c8 ia; c8 oa; c4 (gz_direct g);
   c4 (pick (gz_rd g) (gz_junk g) jk); c4 (pick (gz_rd g) (gz_how g) hw); c4 (gz_again g);
   c8 (pick (gz_rd g) (gz_start g) st); c4 (pick (gz_rd g) (gz_eof g) ef); c4 (gz_past g);
   c4 (gz_level g); c4 (gz_strategy g);
   c4 (pick (negb (gz_rd g)) (gz_reset g) rs); c4 (pick (negb (gz_rd g)) (gz_finish g) fn);
   c8 (gz_skip g); c4 (gz_err g); CB 4 pad2; c8 ma].
Definition pr_postU (g : gzst) (oa no ao : Z) (zr1 zr2 : list byte) : list cell :=
  [c4 (gz_avail_in g); CB 12 zr1; c8 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no);
   c4 (pick (gz_has_def g) (gz_avail_out g) ao); CB 76 zr2].

Lemma pr_get136 : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsUS m (p + 136) [c8 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  change (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
    with (pr_preU g pa ma ia oa nx st jk hw ef rs fn pad1 pad2
          ++ [c8 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))] ++ pr_postU g oa no ao zr1 zr2) in Hc.
  apply rw_cells_app in Hc as [_ H2]. apply rw_cells_app in H2 as [H3 _].
  change (cells_size (pr_preU g pa ma ia oa nx st jk hw ef rs fn pad1 pad2)) with 136%nat in H3. exact H3.
Qed.

 
Lemma pr_cells_size : forall g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  cells_size (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) = 248%nat.
Proof. reflexivity. Qed.

 
Lemma pr_snoc_cell : forall (m : mem) a k J c, rw_cells psegsUS m a [CB k J] -> rw_cells psegsUS m (a + Z.of_nat k) [C1 c] ->
  length J = k -> rw_cells psegsUS m a [CB (S k) (J ++ [c])].
Proof.
  intros m a k J c H1 H2 L.
  assert (C : rw_cells psegsUS m a ([CB k J] ++ [C1 c])).
  { apply rw_cells_app. split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  apply (pr_rebytes m a _ _ C).
  - cbn [cells_wf cell_wf]. rewrite length_app. cbn [length]. split; [lia| exact I].
  - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.

 
Lemma pr_munch2 : forall (m m' : mem) l1 h1 l2 h2 a, Frame.munch [(l1, h1); (l2, h2)] m m' -> 0 <= a < 2^64 ->
  ~ (l1 <= a < h1) -> ~ (l2 <= a < h2) -> m' (wa a) = m (wa a).
Proof.
  intros m m' l1 h1 l2 h2 a MU Ha H1 H2. apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside].
  split; [exact H1 | split; [exact H2 | exact I]].
Qed.

 
Lemma pr_stk_agree : forall (m m' : mem) lo hi, stk psegsUS m lo hi -> wmono psegsUS m m' ->
  (forall a, lo <= a < hi -> m' (wa a) = m (wa a)) -> stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) WM E. split; [exact H1|]. split; [exact H2|].
  intros a Ha. destruct (H a Ha) as (Hw & b & Hb). split; [exact (WM _ Hw)|].
  exists b. unfold mrd in *. rewrite (E a Ha). exact Hb.
Qed.

 
Lemma pr_depth_vsn : 48 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vsnprintf.VSN_DEPTH <= GzVprintfSU.GZVPRINTF_DEPTH_U.
Proof.
  unfold GzVprintfSU.GZVPRINTF_DEPTH_U.
  pose proof (Z.le_max_r (Z.max GzWriteDSU.GZERROR_DEPTH_U GzVacateSU.GZVACATE_DEPTH_U)
                (Z.max (Z.max GzWriteDSU.GZINIT_DEPTH_U GzWriteDSU.GZZERO_DEPTH_U)
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vsnprintf.VSN_DEPTH)) as M1.
  pose proof (Z.le_max_r (Z.max GzWriteDSU.GZINIT_DEPTH_U GzWriteDSU.GZZERO_DEPTH_U)
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vsnprintf.VSN_DEPTH) as M2.
  lia.
Qed.

 
Lemma pr_ranges_next : forall g v, gz_ranges g -> gz_ranges (gz_set_next_in v g).
Proof. intros g v H. exact H. Qed.

Lemma pr_ranges_in : forall g b s s', gz_ranges g -> gz_in g = Some (b, s) -> Forall (fun c => 0 <= c < 256) s' ->
  gz_ranges (gz_set_in (Some (b, s')) g).
Proof.
  intros g b s s' H E B.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                 & H20 & H21 & (B1 & B2 & B3 & B4) & H23).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
          (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
          (conj (conj B1 (conj B2 (conj B B4))) H23)))))))))))))))))))))).
Qed.

 
Lemma pr_wokw_out : forall g b s bs2 ni,
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> gz_in g = Some (b, s) ->
  GzWrite_m.zlen bs2 = 2 * gz_want g -> GzWrite_m.byte_list bs2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.in_okv ni (gz_avail_in g) (gz_want g) (gz_size g) ->
  GzWriteRun.gz_wokw (gz_set_next_in ni (gz_set_avail_in (gz_avail_in g) (gz_set_in (Some (b, bs2)) g))).
Proof.
  intros g b s bs2 ni [W X] NZ E L B I. split.
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.wok_setin_av g b bs2 ni (gz_avail_in g) W NZ
             (ex_intro _ s E) L B I).
  - destruct X as (X1 & X2 & X3). split; [exact X1|]. split; [exact X2| exact X3].
Qed.

Section GzVprintfPrintfU.
  Context {rc : runConstT}.

   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Notation ARGS := (GzVprintfSU.args_vpU sched_fp rclientS).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                   prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                    rauxv_okS).

   
  Hypothesis RHB : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis SCF : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis SCB : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis RHH : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis RXH : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis PRH : GzCallP.GZ_PRELRO_HSTORE psegsUS RHEAP prelro0S.
  Hypothesis APX : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis RPX : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis RPC : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis TLC : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis RHT : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis BMI : GzCallP.BMAP_IN bmapS.
  Hypothesis RHF : GzCallP.GZ_RHEAP_FRAME psegsUS RHEAP.
  Hypothesis RPS : GzCallP.GZ_RPRES_STK psegsUS rpresS.
  Hypothesis RXF : GzCallP.GZ_RAUXV_FRAME psegsUS rauxv_okS.
  Hypothesis SHF : GzDpostSeqP.GZ_RPRES_SHIFT rpresS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis RTR : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis RWK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis RLS : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis RRS : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis RCB : GzCstoreP.GZ_RCLIENT_BLK rclientS.
  Hypothesis BMK : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis RND : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis RDJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis RPO : GzCallP.GZ_RHEAP_POS RHEAP.

   
  Lemma pr_owned_disj : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (g : gzst)
      (b1 b2 : N) (k1 k2 : block),
    RHEAP st LB m -> gz_in_heap L g LB ->
    In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 -> L b1 = Some k1 -> L b2 = Some k2 ->
    blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1.
  Proof using RDJ.
    intros st LB m L g b1 b2 k1 k2 RH (ND & HIN & HID) I1 I2 NE E1 E2.
    destruct (HIN b1 I1) as (k1' & E1' & IL1). rewrite E1 in E1'. injection E1' as <-.
    destruct (HIN b2 I2) as (k2' & E2' & IL2). rewrite E2 in E2'. injection E2' as <-.
    apply (RDJ st LB m k1 k2 RH IL1 IL2).
    intros EI. exact (NE (HID b1 b2 k1 k2 I1 I2 E1 E2 EI)).
  Qed.

  

  Lemma pr_callee_preU : forall (D TICKS D' TICKS' : Z) (m m2 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' sp sp' tp : word) (fc : bv 32) (lo B : Z) (W : Z -> Prop),
    0 <= D' -> 48 + D' <= D -> TICKS' <= TICKS ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    bv_unsigned sp' = bv_unsigned sp - 48 -> bv_unsigned ra' mod 2 = 0 ->
    (forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ (bv_unsigned sp - 48 <= bv_unsigned x < bv_unsigned sp) -> ~ W (bv_unsigned x) -> m2 x = m x) ->
    Frame.wmono psegsUS m m2 -> mem_inv psegsUS m2 -> stk psegsUS m2 lo (bv_unsigned sp - 48) ->
    cpre D' TICKS' m2 st d LB LBL ra' sp' tp fc lo B.
  Proof using RHB SCF SCB RHH RXH PRH APX RPX RPC TLC RHT.
    intros D TICKS D' TICKS' m m2 st d LB LBL ra ra' sp sp' tp fc lo B W HD' HDD HTT Hpre Hsp' Hra' HW U WM MI2 ST2.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    assert (UB : forall x : word, bv_unsigned x < ATOP -> ~ GzCallP.gz_in_blks (LB ++ LBL) (bv_unsigned x) -> m2 x = m x).
    { intros x Hx Hb. apply U; [lia|]. intros Hin. exact (Hb (HW _ Hin)). }
    assert (MX : DrvAgree.magree psegsUS (fun a => GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) m m2).
    { intros a Ha Hx. split; [| apply WM].
      apply U; rewrite wa_unsigned by lia.
      - destruct Hx as [Hx|[Hx|Hx]]; [lia | lia | pose proof (SCB a Hx); lia].
      - intros Hin. subst tp. exact (APX st (LB ++ LBL) m a HR (HW _ Hin) Hx). }
    split.
    - split; [exact (RHH st (LB ++ LBL) m m2 HR WM UB)|].
      split; [exact HL|]. split; [exact HND|].
      split.
      { apply (RXH st (LB ++ LBL) m m2 B HAUX HR WM).
        intros x [[Hx Hb]|Hx]; [exact (UB x Hx Hb)| apply U; [lia|]]. intros Hin.
        destruct (HW _ Hin) as (k & Hk & Hr). pose proof (RHB st (LB ++ LBL) m k HR Hk). lia. }
      split; [lia|].
      split.
      { split.
        { apply (SysCellsP.sys_cells_magree psegsUS AddrUS.d_fabsent _ m m2 _ MX); [| exact HSYS].
          intros a Ha. left. exact Ha. }
        split; [rewrite Hsp'; exact ST2|]. split; [lia|]. split; [exact MI2|]. split; [lia | exact HTP]. }
      split.
      { split; [| split; [lia | exact HEAP2]].
        apply (DrvAgree.rw_cells_magree psegsUS _ m m2 _ _ MX HERR). cbn [cells_size csize].
        intros a Ha. right. left. lia. }
      split.
      { apply (SCF m m2 d HSCH WM). intros x Hx. pose proof (SCB _ Hx) as HxB.
        apply U; [lia|]. intros Hin. apply (APX st (LB ++ LBL) m (bv_unsigned x) HR (HW _ Hin)).
        right. right. exact Hx. }
      split; [exact HATOP | exact HBRK].
    - split; [exact HTPE|]. split; [rewrite Hsp'; lia|].
      split; [exact Hra'|]. split; [exact HFRM|]. split; [exact HB47|].
      split; [exact (PRH st (LB ++ LBL) m m2 HPRL HR WM UB)|].
      split.
      { destruct HLOC as (H48 & L & c & HL1 & HL2 & HROM). split; [exact H48|].
        assert (RP : rpresS (LB ++ LBL) (bv_unsigned sp) W m m2).
        { apply (RPX (LB ++ LBL) lo (bv_unsigned sp) _ m m2 HATOP); [| exact WM |].
          - intros k Hk. exact (proj2 (proj2 (RHB st (LB ++ LBL) m k HR Hk))).
          - intros x Hx Hn. apply U; [lia | exact Hn]. }
        pose proof HL2 as [HL2w (HL2a & HL2b & _)].
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ HL2w) in HL2b.
        cbn [cells_size csize] in HL2b.
        pose proof HL1 as [HL1w (HT0 & HT1 & _)].
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ HL1w) in HT1.
        cbn [cells_size csize] in HT1.
        destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsUS m2 (bv_unsigned L + 40) ltac:(lia) ltac:(lia) HROM) as (c' & HC').
        exists L, c'. split; [| split; [exact HC' | exact HROM]].
        apply (GzDpostSeqP.gzpn_ro_cells_agree psegsUS m m2 _ _ HL1). cbn [cells_size csize]. intros i Hi.
        assert (Hti : 0 <= Z.of_nat i < 8) by lia.
        destruct (TLC (LB ++ LBL) (bv_unsigned sp) (Z.of_nat i) Hti) as (HCL & HNX).
        subst tp.
        assert (NX : ~ W (bv_unsigned (Z_to_bv 64 RATPS) - 48 + Z.of_nat i)).
        { intros Hin. destruct (HW _ Hin) as (kb & Hkb & Hr).
          apply (RHT st (LB ++ LBL) m (bv_unsigned (Z_to_bv 64 RATPS) - 48 + Z.of_nat i) HR);
            [exists kb; split; [exact Hkb | lia] | lia]. }
        destruct (RPC (LB ++ LBL) (bv_unsigned sp) _ m m2
                    (bv_unsigned (Z_to_bv 64 RATPS) - 48 + Z.of_nat i) RP ltac:(lia) HCL NX) as [E _].
        exact E. }
      split; [exact HSCHB|]. split; [exact HAN0|]. split; [lia|]. split; [exact HCFG | exact HIDS].
  Qed.

  

  Lemma pr_same_preU : forall (D TICKS TICKS' : Z) (m m2 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp tp : word) (fc fc' : bv 32) (lo B : Z) (W : Z -> Prop),
    0 <= D -> TICKS' <= TICKS ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B -> frm0 fc' ->
    (forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ (bv_unsigned sp - D <= bv_unsigned x < bv_unsigned sp) -> ~ W (bv_unsigned x) -> m2 x = m x) ->
    Frame.wmono psegsUS m m2 -> mem_inv psegsUS m2 -> stk psegsUS m2 lo (bv_unsigned sp) ->
    cpre D TICKS' m2 st d LB LBL ra sp tp fc' lo B.
  Proof using RHB SCF SCB RHH RXH PRH APX RPX RPC TLC RHT.
    intros D TICKS TICKS' m m2 st d LB LBL ra sp tp fc fc' lo B W HD0 HTT Hpre HFRM' HW U WM MI2 ST2.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    assert (UB : forall x : word, bv_unsigned x < ATOP -> ~ GzCallP.gz_in_blks (LB ++ LBL) (bv_unsigned x) -> m2 x = m x).
    { intros x Hx Hb. apply U; [lia|]. intros Hin. exact (Hb (HW _ Hin)). }
    assert (MX : DrvAgree.magree psegsUS (fun a => GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) m m2).
    { intros a Ha Hx. split; [| apply WM].
      apply U; rewrite wa_unsigned by lia.
      - destruct Hx as [Hx|[Hx|Hx]]; [lia | lia | pose proof (SCB a Hx); lia].
      - intros Hin. subst tp. exact (APX st (LB ++ LBL) m a HR (HW _ Hin) Hx). }
    split.
    - split; [exact (RHH st (LB ++ LBL) m m2 HR WM UB)|].
      split; [exact HL|]. split; [exact HND|].
      split.
      { apply (RXH st (LB ++ LBL) m m2 B HAUX HR WM).
        intros x [[Hx Hb]|Hx]; [exact (UB x Hx Hb)| apply U; [lia|]]. intros Hin.
        destruct (HW _ Hin) as (k & Hk & Hr). pose proof (RHB st (LB ++ LBL) m k HR Hk). lia. }
      split; [exact HSPB|].
      split.
      { split.
        { apply (SysCellsP.sys_cells_magree psegsUS AddrUS.d_fabsent _ m m2 _ MX); [| exact HSYS].
          intros a Ha. left. exact Ha. }
        split; [exact ST2|]. split; [exact HLOD|]. split; [exact MI2|]. split; [exact HSAP | exact HTP]. }
      split.
      { split; [| split; [exact HEAP1 | exact HEAP2]].
        apply (DrvAgree.rw_cells_magree psegsUS _ m m2 _ _ MX HERR). cbn [cells_size csize].
        intros a Ha. right. left. lia. }
      split.
      { apply (SCF m m2 d HSCH WM). intros x Hx. pose proof (SCB _ Hx) as HxB.
        apply U; [lia|]. intros Hin. apply (APX st (LB ++ LBL) m (bv_unsigned x) HR (HW _ Hin)).
        right. right. exact Hx. }
      split; [exact HATOP | exact HBRK].
    - split; [exact HTPE|]. split; [exact HSP16|].
      split; [exact HRA2|]. split; [exact HFRM'|]. split; [exact HB47|].
      split; [exact (PRH st (LB ++ LBL) m m2 HPRL HR WM UB)|].
      split.
      { destruct HLOC as (H48 & L & c & HL1 & HL2 & HROM). split; [exact H48|].
        assert (RP : rpresS (LB ++ LBL) (bv_unsigned sp) W m m2).
        { apply (RPX (LB ++ LBL) lo (bv_unsigned sp) _ m m2 HATOP); [| exact WM |].
          - intros k Hk. exact (proj2 (proj2 (RHB st (LB ++ LBL) m k HR Hk))).
          - intros x Hx Hn. apply U; [lia | exact Hn]. }
        pose proof HL2 as [HL2w (HL2a & HL2b & _)].
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ HL2w) in HL2b.
        cbn [cells_size csize] in HL2b.
        pose proof HL1 as [HL1w (HT0 & HT1 & _)].
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ HL1w) in HT1.
        cbn [cells_size csize] in HT1.
        destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsUS m2 (bv_unsigned L + 40) ltac:(lia) ltac:(lia) HROM) as (c' & HC').
        exists L, c'. split; [| split; [exact HC' | exact HROM]].
        apply (GzDpostSeqP.gzpn_ro_cells_agree psegsUS m m2 _ _ HL1). cbn [cells_size csize]. intros i Hi.
        assert (Hti : 0 <= Z.of_nat i < 8) by lia.
        destruct (TLC (LB ++ LBL) (bv_unsigned sp) (Z.of_nat i) Hti) as (HCL & HNX).
        subst tp.
        assert (NX : ~ W (bv_unsigned (Z_to_bv 64 RATPS) - 48 + Z.of_nat i)).
        { intros Hin. destruct (HW _ Hin) as (kb & Hkb & Hr).
          apply (RHT st (LB ++ LBL) m (bv_unsigned (Z_to_bv 64 RATPS) - 48 + Z.of_nat i) HR);
            [exists kb; split; [exact Hkb | lia] | lia]. }
        destruct (RPC (LB ++ LBL) (bv_unsigned sp) _ m m2
                    (bv_unsigned (Z_to_bv 64 RATPS) - 48 + Z.of_nat i) RP ltac:(lia) HCL NX) as [E _].
        exact E. }
      split; [exact HSCHB|]. split; [exact HAN0|]. split; [lia|]. split; [exact HCFG | exact HIDS].
  Qed.

  

  Lemma pr_close : forall (sp tp : word) (LB LBL LBL2 LBLf : list block) (lo B p : Z) (m m2 mf : mem) (st2 stf : PState)
      (d d2 df : DS) (fc2 fcf : bv 32) (g g2 : gzst) (Xt : Z -> Prop),
    cpost sp tp LB LBL (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d2 LBL2) p g2 a) lo m st2 d2 m2 LBL2 fc2 B ->
    gz_bkeep d d2 LBL (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d2 LBL2) p g2 a) ->
    gz_lkeep bmapS d d2 LBL LBL2 ->
    (forall a, gzfp (Lof d2 LBL2) p g2 a -> gzfp (Lof d LBL) p g a \/ ~ rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) -> lbl_relS (DState.d_blocks d) LBL ->
    cpost sp tp LB LBL2 Xt lo m2 stf df mf LBLf fcf B ->
    gz_bkeep d2 df LBL2 Xt -> gz_lkeep bmapS d2 df LBL2 LBLf -> GzKeepSeqP.gz_oldkeep d2 df ->
    DState.d_alloc_n d <= DState.d_alloc_n d2 ->
    (forall a, Xt a -> gzfp (Lof d2 LBL2) p g2 a \/ gzfp (Lof d LBL) p g a \/ ~ rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
    cpost sp tp LB LBL (fun a => gzfp (Lof d LBL) p g a) lo m stf df mf LBLf fcf B
    /\ gz_bkeep d df LBL (fun a => gzfp (Lof d LBL) p g a)
    /\ gz_lkeep bmapS d df LBL LBLf.
  Proof using RTR RWK RLS RRS RCB BMK RND.
    intros sp tp LB LBL LBL2 LBLf lo B p m m2 mf st2 stf d d2 df fc2 fcf g g2 Xt CP2 BK2 LK2 ED2 IDS LR CPt BKt
      LKt OKt AL2 XT.
    pose proof CP2 as (DP2 & _ & _ & _). pose proof CPt as (DPt & XPt & NDt & IDSt).
    pose proof DP2 as (_ & _ & _ & HR2 & LR2 & _ & _ & _ & _ & KP2).
    assert (CL : forall a, ((gzfp (Lof d LBL) p g a \/ gzfp (Lof d2 LBL2) p g2 a) \/ Xt a) ->
                   rclientS (LB ++ LBL) (bv_unsigned sp) a -> gzfp (Lof d LBL) p g a).
    { intros a [[HE | HC] | HT] HCL.
      - exact HE.
      - destruct (ED2 a HC) as [HE | HN]; [exact HE | contradiction].
      - destruct (XT a HT) as [HC | [HE | HN]]; [| exact HE | contradiction].
        destruct (ED2 a HC) as [HE | HN]; [exact HE | contradiction]. }
    assert (CLB : forall k a, In k LBL -> blk_addr k <= a < blk_addr k + blk_size k ->
                    rclientS (LB ++ LBL) (bv_unsigned sp) a).
    { intros k a Hk Ha. apply RCB. exists k. split; [apply in_or_app; right; exact Hk | exact Ha]. }
    pose proof (GzDpostSeqP.gz_dpost_trans psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RTR RWK RLS sp tp LB LBL LBL2 LBLf _ Xt lo B m m2 mf st2 stf d2 df DP2 DPt KP2) as DPc.
    split; [| split].
    - split; [| exact (conj XPt (conj NDt IDSt))].
      destruct DPc as (MI & STK & AUX & RH & LRf & RP & SC & EC & SR & KP).
      refine (conj MI (conj STK (conj AUX (conj RH (conj LRf (conj _ (conj SC (conj EC (conj SR _))))))))).
      + apply (RRS (LB ++ LBL) (bv_unsigned sp) _ _ m mf RP).
        intros a [HXa | HS] HC; [left; exact (CL a HXa HC) | right; exact HS].
      + intros k Hk. destruct (KP k Hk) as [Hin | Hall]; [left; exact Hin | right].
        intros a Ha. exact (CL a (Hall a Ha) (CLB k a Hk Ha)).
    - intros x e Lx. destruct (BK2 x e Lx) as [L2 | K2].
      + destruct (BKt x e L2) as [Lf | Kt]; [left; exact Lf | right].
        intros k Hk Hid a Ha. apply (CL a); [| exact (CLB k a Hk Ha)].
        destruct (KP2 k Hk) as [Hk2 | Hall]; [right; exact (Kt k Hk2 Hid a Ha) | left; exact (Hall a Ha)].
      + right. intros k Hk Hid a Ha. exact (CL a (or_introl (K2 k Hk Hid a Ha)) (CLB k a Hk Ha)).
    - intros x e k Ld Lf Mk.
      assert (Xlt : Z.of_N x < DState.d_alloc_n d2).
      { pose proof (GzKeepSeqP.lookup_some_mem_k _ x e Ld) as Hm. rewrite Forall_forall in IDS.
        pose proof (IDS _ Hm) as H. cbn in H. lia. }
      pose proof (OKt x e Xlt Lf) as L2.
      pose proof (LK2 x e k Ld L2 Mk) as Hk2.
      assert (NDI2 : List.NoDup (map blk_id LBL2)).
      { pose proof (RND st2 _ m2 HR2) as NDI. rewrite map_app in NDI. exact (List.NoDup_app_remove_l _ _ NDI). }
      assert (M2 : bmapS (DState.d_blocks d2) LBL2 x = Some k).
      { apply (BMK (DState.d_blocks d) LBL (DState.d_blocks d2) LBL2 x k LR LR2 NDI2 Mk); [| exact Hk2].
        rewrite Ld, L2. reflexivity. }
      exact (LKt x e k L2 Lf M2).
  Qed.

   
  Lemma pr_weaken : forall (sp tp : word) (LB LBL LBLf : list block) (lo B : Z) (m mf : mem) (stf : PState) (d df : DS)
      (fcf : bv 32) (X Y : Z -> Prop),
    cpost sp tp LB LBL X lo m stf df mf LBLf fcf B -> gz_bkeep d df LBL X -> (forall a, X a -> Y a) ->
    cpost sp tp LB LBL Y lo m stf df mf LBLf fcf B /\ gz_bkeep d df LBL Y.
  Proof using RWK.
    intros sp tp LB LBL LBLf lo B m mf stf d df fcf X Y CP BK XY. split.
    - destruct CP as (DP & XP & ND & IDS). split; [| exact (conj XP (conj ND IDS))].
      destruct DP as (MI & STK & AUX & RH & LRf & RP & SC & EC & SR & KP).
      refine (conj MI (conj STK (conj AUX (conj RH (conj LRf (conj _ (conj SC (conj EC (conj SR _))))))))).
      + apply (RWK _ _ _ _ _ _ m mf RP); [lia | intros b Hb; exact Hb |].
        intros a [Ha | Ha]; [left; exact (XY a Ha) | right; exact Ha].
      + intros k Hk. destruct (KP k Hk) as [Hin | Hall]; [left; exact Hin | right].
        intros a Ha. exact (XY a (Hall a Ha)).
    - intros x e Lx. destruct (BK x e Lx) as [L | K]; [left; exact L | right].
      intros k Hk Hid a Ha. exact (XY a (K k Hk Hid a Ha)).
  Qed.

   
  Lemma pr_trans2 : forall (sp tp : word) (LB LBL2 LBL4 LBL6 : list block) (Xa Xb : Z -> Prop) (lo B : Z)
      (m2 m5 m6 : mem) (st4 st6 : PState) (d2 d4 d6 : DS) (fc4 fc6 : bv 32),
    cpost sp tp LB LBL2 Xa lo m2 st4 d4 m5 LBL4 fc4 B -> gz_bkeep d2 d4 LBL2 Xa -> gz_lkeep bmapS d2 d4 LBL2 LBL4 ->
    cpost sp tp LB LBL4 Xb lo m5 st6 d6 m6 LBL6 fc6 B -> gz_bkeep d4 d6 LBL4 Xb -> gz_lkeep bmapS d4 d6 LBL4 LBL6 ->
    GzKeepSeqP.gz_oldkeep d4 d6 -> DState.d_alloc_n d2 <= DState.d_alloc_n d4 ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d2) (DState.d_blocks d2) -> lbl_relS (DState.d_blocks d2) LBL2 ->
    cpost sp tp LB LBL2 (fun a => Xa a \/ Xb a) lo m2 st6 d6 m6 LBL6 fc6 B
    /\ gz_bkeep d2 d6 LBL2 (fun a => Xa a \/ Xb a) /\ gz_lkeep bmapS d2 d6 LBL2 LBL6.
  Proof using RTR RWK RLS BMK RND.
    intros sp tp LB LBL2 LBL4 LBL6 Xa Xb lo B m2 m5 m6 st4 st6 d2 d4 d6 fc4 fc6 CPa BKa LKa CPb BKb LKb OKb AL IDS LR.
    pose proof CPa as (DPa & _ & _ & _). pose proof CPb as (DPb & XPb & NDb & IDSb).
    pose proof DPa as (_ & _ & _ & HRa & LRa & _ & _ & _ & _ & KPa).
    split; [| split].
    - split; [| exact (conj XPb (conj NDb IDSb))].
      exact (GzDpostSeqP.gz_dpost_trans psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
               RTR RWK RLS sp tp LB LBL2 LBL4 LBL6 Xa Xb lo B m2 m5 m6 st4 st6 d4 d6 DPa DPb KPa).
    - intros x e Lx. destruct (BKa x e Lx) as [L4 | Ka].
      + destruct (BKb x e L4) as [L6 | Kb]; [left; exact L6 | right].
        intros k Hk Hid a Ha. destruct (KPa k Hk) as [Hk4 | Hall].
        * right. exact (Kb k Hk4 Hid a Ha).
        * left. exact (Hall a Ha).
      + right. intros k Hk Hid a Ha. left. exact (Ka k Hk Hid a Ha).
    - intros x e k L2 L6 M2.
      assert (Xlt : Z.of_N x < DState.d_alloc_n d4).
      { pose proof (GzKeepSeqP.lookup_some_mem_k _ x e L2) as Hm. rewrite Forall_forall in IDS.
        pose proof (IDS _ Hm) as H. cbn in H. lia. }
      pose proof (OKb x e Xlt L6) as L4.
      pose proof (LKa x e k L2 L4 M2) as Hk4.
      assert (NDI4 : List.NoDup (map blk_id LBL4)).
      { pose proof (RND st4 _ m5 HRa) as NDI. rewrite map_app in NDI. exact (List.NoDup_app_remove_l _ _ NDI). }
      assert (M4 : bmapS (DState.d_blocks d4) LBL4 x = Some k).
      { apply (BMK (DState.d_blocks d2) LBL2 (DState.d_blocks d4) LBL4 x k LR LRa NDI4 M2); [| exact Hk4].
        rewrite L2, L4. reflexivity. }
      exact (LKb x e k L4 L6 M4).
  Qed.

   
  Lemma pr_ahandle : forall (m : mem) (d : DS) LBL p g,
    gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g -> gz_ahandle psegsUS bmapS gz_defrep gz_infrep gz_rhinv m d LBL p g.
  Proof using.
    intros m d LBL p g (Hm & Hr & Hh & Hw & Hi). split; [| exact Hi].
    split; [exact Hr|]. split.
    - intros E. rewrite Hm in E. unfold GZ_WRITE, GZ_READ in E. discriminate E.
    - intros _. exact (conj Hh Hw).
  Qed.

  

  Lemma pr_local_cpost : forall (D TICKS : Z) (m1 mA m2 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' sp tp : word) (fc fc' : bv 32) (lo B : Z) (W X : Z -> Prop),
    48 <= D ->
    cpre D TICKS m1 st d LB LBL ra sp tp fc lo B -> bv_unsigned ra' mod 2 = 0 ->
    (forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL) a) -> (forall a, W a -> X a) ->
    (forall x : word, ~ W (bv_unsigned x) -> mA x = m1 x) ->
    Frame.wmono psegsUS m1 mA -> mem_inv psegsUS mA -> stk psegsUS mA lo (bv_unsigned sp - 48) ->
    Frame.munch [(bv_unsigned sp - D, bv_unsigned sp - 48)] mA m2 -> Frame.wmono psegsUS mA m2 ->
    mem_inv psegsUS m2 -> stk psegsUS m2 lo (bv_unsigned sp - 48) ->
    stk psegsUS m2 (bv_unsigned sp - 48) (bv_unsigned sp) -> frm0 fc' ->
    cpost sp tp LB LBL X lo m1 st d m2 LBL fc' B.
  Proof using RHB SCF SCB RHH RXH PRH APX RPX RPC TLC RHT RHF RPS RXF RTR RWK SHF.
    intros D TICKS m1 mA m2 st d LB LBL ra ra' sp tp fc fc' lo B W X HD CPRE Hra' HW HWX U WM1 MIA STA MU2 WM2 MI2 ST2
      STF FRM'.
    pose proof CPRE as ((_ & _ & _ & _ & _ & (_ & _ & HLOD & _ & _ & _) & _) & _).
    pose proof STA as (STA0 & _).
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    set (spk := Z_to_bv 64 (bv_unsigned sp - 48)).
    assert (SPK : bv_unsigned spk = bv_unsigned sp - 48) by (unfold spk; rewrite unsigned_lit by lia; reflexivity).
    assert (CPRE' : cpre (D - 48) TICKS mA st d LB LBL ra' spk tp fc lo B).
    { apply (pr_callee_preU D TICKS (D - 48) TICKS m1 mA st d LB LBL ra ra' sp spk tp fc lo B W);
        [lia | lia | lia | exact CPRE | exact SPK | exact Hra' | exact HW | | exact WM1 | exact MIA | exact STA].
      intros x _ Hn. exact (U x Hn). }
    assert (CPk : cpost spk tp LB LBL X lo mA st d m2 LBL fc B).
    { apply (GzDpostSeqP.gz_call_post_frame psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
               rauxv_okS RATPS prelro0S RHF RHB RPS RXF SCF SCB (D - 48) TICKS mA st d LB LBL ra' spk tp fc lo B
               (bv_unsigned sp - D) m2 X CPRE'); rewrite ?SPK; [lia | exact MU2 | exact WM2 | exact MI2 | exact ST2]. }
    assert (CPf : cpost sp tp LB LBL X lo m1 st d m2 LBL fc B).
    { apply (GzDpostSeqP.gz_call_post_seq_wf psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
               rauxv_okS RATPS prelro0S RHH RHB RPX RXH SCF SCB APX RTR RWK SHF D TICKS m1 st d LB LBL ra sp spk tp fc fc
               lo B mA m2 m2 X X st d LBL CPRE); rewrite ?SPK;
        [lia | | exact WM1 | exact CPk | | apply wmono_refl | exact MI2 | exact STF | ].
      - intros x _ Hn. apply U. intros Hw. exact (Hn (HWX _ Hw)).
      - intros x _ _. reflexivity.
      - intros a Ha. left. exact Ha. }
    destruct CPf as (DP & (_ & CB) & ND & IDS). exact (conj DP (conj (conj FRM' CB) (conj ND IDS))).
  Qed.

  

  Lemma pr_gzrest_in : forall (m m' : mem) L p g g2 pa ma ia oa b s k,
    gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa -> gz_apart L g p -> NoDup (gz_blks g) ->
    Frame.wmono psegsUS m m' -> gz_in g = Some (b, s) -> L b = Some k ->
    gz_path_blk g2 = gz_path_blk g -> gz_path g2 = gz_path g -> gz_msg g2 = gz_msg g -> gz_err g2 = gz_err g ->
    gz_out g2 = gz_out g -> gz_out_live g2 = gz_out_live g -> gz_strm g2 = gz_strm g -> gz_bufs g2 = gz_bufs g ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a ->
       ~ (blk_addr k <= a < blk_addr k + blk_size k) -> m' (wa a) = m (wa a)) ->
    (forall b' k', In b' (gz_owned g) -> b' <> b -> L b' = Some k' ->
       blk_addr k' + blk_size k' <= blk_addr k \/ blk_addr k + blk_size k <= blk_addr k') ->
    (gz_bufs g2 = true -> buf_ok psegsUS m' L (gz_in g2) ia (fst (gz_in_live g2)) (snd (gz_in_live g2))) ->
    gzrest psegsUS gz_defrep gz_infrep m' L p g2 pa ma ia oa.
  Proof using FDH FIH.
    intros m m' L p g g2 pa ma ia oa b s k (Hpb & Hpc & Hmsg & Hbuf & Hs) Hap ND Hm Ein Ek EP EPa EM EE EO EOL ES EB
      Ha DJ Hin2.
    destruct (GzZrC2b.in_not_other g b s ND Ein) as (Nself & Npath & Nout & Nmsg & Nstrm).
    assert (AW : forall b' k' a, In b' (gz_owned g) -> b' <> b -> L b' = Some k' ->
                 blk_addr k' <= a < blk_addr k' + blk_size k' -> m' (wa a) = m (wa a)).
    { intros b' k' a Hb' Nb Hk' Hr. apply Ha.
      - right. exists b', k'. split; [exact Hb'|]. split; [exact Hk'| exact Hr].
      - pose proof (Hap b' k' Hb' Hk'). unfold gz_state_w. lia.
      - pose proof (DJ b' k' Hb' Nb Hk'). lia. }
    split; [rewrite EP, EPa; exact Hpb|]. split.
    { rewrite EPa. destruct Hpb as (kp & Hkp & HA & Hn). apply (rw_cells_agree psegsUS m m' pa _ Hpc Hm). intros a Hr.
      apply (AW _ kp a (in_owned_path g) (fun E => Npath (eq_sym E)) Hkp). cbn [cells_size csize] in Hr. lia. }
    split.
    { unfold msg_ok in *. rewrite EM, EE. destruct (gz_msg g) as [|bm sm] eqn:Em; [exact Hmsg|].
      destruct Hmsg as (He & (km & Hkm & HA & Hn) & Hc). split; [exact He|]. split; [exists km; auto|].
      apply (rw_cells_agree psegsUS m m' ma _ Hc Hm). intros a Hr.
      apply (AW bm km a (in_owned_msg g bm sm Em) (Nmsg bm sm eq_refl) Hkm). cbn [cells_size csize] in Hr. lia. }
    split.
    { intros Hb2. split; [exact (Hin2 Hb2)|]. rewrite EO, EOL. rewrite EB in Hb2. destruct (Hbuf Hb2) as [_ Ho].
      apply (buf_ok_agree psegsUS m m' L _ _ _ _ Ho Hm). intros bo so ko a E Hko Hr.
      exact (AW bo ko a (in_owned_out g bo so E) (Nout bo so E) Hko Hr). }
    { unfold gz_strm_ok in *. rewrite ES. destruct (gz_strm g) as [|z ds|z st] eqn:Es; [exact I| |].
      - destruct Hs as [Hd Hk]. split; [|exact Hk].
        apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity| exact Hm|].
        intros a [Hz|(b' & k' & Hb' & Hk2 & Hr)].
        + apply Ha.
          * left. unfold gz_zs_kept in Hz. lia.
          * unfold gz_zs_kept, gz_state_w in *. lia.
          * pose proof (Hap b k (in_owned_in g b s Ein) Ek). unfold gz_zs_kept in Hz. lia.
        + assert (Ho : In b' (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb').
          exact (AW b' k' a (in_owned_strm g b' Ho) (Nstrm b' Hb') Hk2 Hr).
      - apply (FIH m m' L L (p + 136) z st Hs); [intros; reflexivity| exact Hm|].
        intros a [Hz|(b' & k' & Hb' & Hk2 & Hr)].
        + apply Ha.
          * left. unfold gz_zs_kept in Hz. lia.
          * unfold gz_zs_kept, gz_state_w in *. lia.
          * pose proof (Hap b k (in_owned_in g b s Ein) Ek). unfold gz_zs_kept in Hz. lia.
        + assert (Ho : In b' (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb').
          exact (AW b' k' a (in_owned_strm g b' Ho) (Nstrm b' Hb') Hk2 Hr). }
  Qed.

   
  Lemma pr_args_bytes : forall (m : mem) L p g LBs (sp tp : word) slots args,
    ARGS m L p g LBs sp tp slots args ->
    Forall (fun a => match a with Printf_model.PA_s s => Forall (fun c => 0 <= c < 256) s | _ => True end) args.
  Proof using.
    intros m L p g LBs sp tp slots args. revert slots.
    induction args as [|a args IH]; intros slots H; [constructor|].
    destruct slots as [|w slots]; [destruct H|]. destruct H as [H1 H2].
    constructor; [| exact (IH slots H2)].
    destruct a as [s|i|u|d0|i|u]; try exact I.
    destruct H1 as (slack & _ & HF & _). eapply Forall_impl; [| exact HF]. intros c Hc. cbn beta in Hc. lia.
  Qed.

   
  Lemma pr_args_fp : forall (m : mem) L p g g2 LBs (sp tp : word) slots args,
    gz_blks g2 = gz_blks g -> gz_self g2 = gz_self g ->
    ARGS m L p g LBs sp tp slots args -> ARGS m L p g2 LBs sp tp slots args.
  Proof using.
    intros m L p g g2 LBs sp tp slots args EB ES. revert slots.
    induction args as [|a args IH]; intros slots H; [destruct slots; exact I|].
    destruct slots as [|w slots]; [destruct H|]. destruct H as [H1 H2].
    split; [| exact (IH slots H2)].
    destruct a; try exact H1.
    hnf in H1 |- *. unfold gzfp in H1 |- *. rewrite EB, ES. exact H1.
  Qed.

   
  Lemma pr_keeps_refl : forall (d : DS) (LBL : list block) (X : Z -> Prop),
    gz_bkeep d d LBL X /\ gz_lkeep bmapS d d LBL LBL /\ GzKeepSeqP.gz_oldkeep d d.
  Proof using BMI.
    intros d LBL X. split; [| split].
    - intros x e Lx. left. exact Lx.
    - intros x e k L1 L2 M. exact (BMI _ _ _ _ M).
    - intros x e _ L. exact L.
  Qed.

   
  #[local] Notation fpW L p g W :=
    (Forall (fun iv : Frame.ivl => fst iv < snd iv /\ forall x, fst iv <= x < snd iv -> gzfp L p g x) W).

   
  Hypothesis HVSN : vsn9_stmtU.
  

  Hypothesis HABR : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block) (sp tp : word)
      (W : list Frame.ivl) (D n lo q : Z) (slots : list word) (args : list Printf_model.parg),
    ARGS m L p g LBs sp tp slots args -> Frame.munch W m m' -> fpW L p g W ->
    1 <= n -> (forall x, D <= x < D + n -> gzfp L p g x) -> ATOP <= lo -> q <= bv_unsigned sp ->
    ATOP < bv_unsigned sp -> (forall x, gz_in_blks LBs x -> x < ATOP) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.ArgsOkD.args_okd D n m' lo q slots args.
  Hypothesis HAKP : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block) (sp tp : word)
      (W : list Frame.ivl) (lo sp' : Z) (slots : list word) (args : list Printf_model.parg),
    ARGS m L p g LBs sp tp slots args -> Frame.munch ((lo, sp') :: W) m m' -> fpW L p g W ->
    ATOP <= lo -> sp' <= bv_unsigned sp -> ATOP < bv_unsigned sp -> (forall x, gz_in_blks LBs x -> x < ATOP) ->
    ARGS m' L p g LBs sp tp slots args.
   
  Hypothesis HPB : forall fmt args ps r, Printf_model2.printf_pieces2 fmt args = Some (ps, r) ->
    Forall (fun c => 0 <= c < 256) fmt ->
    Forall (fun a => match a with Printf_model.PA_s s => Forall (fun c => 0 <= c < 256) s | _ => True end) args ->
    Forall (fun c => 0 <= c < 256) (concat ps).
  Hypothesis HPR : forall fmt args ps r, Printf_model2.printf_pieces2 fmt args = Some (ps, r) ->
    0 <= r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.FmtFp.INT_MAX.
   
  Hypothesis RIM : GzRheapApart.GZ_RHEAP_IMG AddrUS.img_lo AddrUS.img_hi RHEAP.

  Theorem gzv_printf_okU : gzv_printf_stmtU RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS
                             prelro0S rclientS gz_defrep gz_infrep gz_rhinv.
  Proof.
    unfold gzv_printf_stmtU.
    intros ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B A VA fmt slots args ps r
      canary rax u0 u1 u2 c0 c1 c3 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 PRE MID ERRA C0 CONT.
    pose proof PRE as PRE'.
    unfold gzv_preU in PRE'.
    destruct PRE' as (Ha0 & Hp & PTR & Ha1 & Ha2 & AH & CPRE0 & FMT & FMTB & P1 & A64 & AST & AROM & AFP & VA0 & SPVA
                      & VA64 & VAX & ARGS0 & PIECES & PB0 & STAR & NOG & SSP0 & SOUT & LOW0).
    pose proof MID as MID'.
    unfold gzv_midU in MID'. cbv zeta in MID'.
    destruct MID' as ((j & FR) & STK1 & WH1 & SZ1 & CP1 & BK1 & LK1 & SCH1 & CFG1 & CPRE1 & FMT1 & VA1 & ARGS1
                      & (cny & SSP1) & PB1 & LOW1 & ED1 & AL1).
     
    pose proof WH1 as (MD1 & REP1 & HV1 & WI1 & IH1).
    destruct REP1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & Hrest & Hbf & Hmd & Hap).
    pose proof CPRE1 as CPR.
    destruct CPR as ((HR1 & HL1 & HND1 & HAUX1 & HSPB1 & (HSYS1 & HSTK1 & HLOD1 & HMI1 & HSAP1 & HTP1) & HERRP1 & HSCH1
                      & HATOP1 & HBRK1)
                     & (HTPE1 & HSP16 & HRA2 & HFRM1 & HB471 & HPRL1 & HLOC1 & HSCHB1 & HAN01 & HANT1 & HCFG1 & HIDS1)).
    pose proof WI1 as (W1 & H136).
    destruct (H136 SZ1) as (b & s & k & Ein & Ek & C136).
    pose proof W1 as (Wk & Wx).
    pose proof Wk as (WMD & W8 & W2 & WDR & WSK & WAG & WRS & WFN & WZ0 & WZN).
    destruct (WZN SZ1) as (WSZ & (b' & s' & Ein' & LS & BS) & WNX & WD1 & WD0).
    rewrite Ein in Ein'. injection Ein' as <- <-.
    pose proof Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hstr).
    assert (Bf : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff; apply Z.eqb_neq; exact SZ1).
    destruct (Hbuf Bf) as [Hbi Hbo].
    rewrite Ein in Hbi. destruct Hbi as ((k' & Hk' & HIA & HIN) & HLH & HHI & j1 & j2 & CIN).
    rewrite Ek in Hk'. injection Hk' as <-.
     
    assert (KIN : In k (LB ++ LBL1)) by (apply in_or_app; right; exact (BMI _ _ _ _ Ek)).
    destruct (RHB st1 (LB ++ LBL1) m1 k HR1 KIN) as (K0 & K1 & K2).
    pose proof (RPO st1 (LB ++ LBL1) m1 k HR1 KIN) as KP.
    pose proof (RIM st1 (LB ++ LBL1) m1 k HR1 KIN) as KIMG.
    pose proof (@ATOP_hi rc) as HAT. pose proof (@ATOP_lo rc) as HAL.
    assert (PSB : 0 < p /\ p + 248 <= ATOP).
    { destruct Hself as (ks & Hks & HA & HN).
      destruct (RHB st1 (LB ++ LBL1) m1 ks HR1 (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks)))) as (A0 & A1 & A2).
      pose proof (RPO st1 (LB ++ LBL1) m1 ks HR1 (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks)))) as AP.
      clear - AP A2 HA HN. lia. }
    unfold GzWrite_m.zlen in LS.
     
    assert (GB : exists q, (if gz_avail_in g1 =? 0 then gz_set_next_in (GpBuf 0) g1 else g1)
                            = gz_set_next_in (GpBuf q) g1
                 /\ 0 <= q /\ q + gz_avail_in g1 <= gz_size g1
                 /\ gz_in_live g1 = (q, q + gz_avail_in g1)
                 /\ (gz_avail_in g1 <> 0 -> gz_next_in g1 = GpBuf q) /\ (gz_avail_in g1 = 0 -> q = 0)).
    { destruct (Z.eqb_spec (gz_avail_in g1) 0) as [A0 | A1].
      - exists 0. split; [reflexivity|]. split; [clear; lia|]. split; [clear - A0 WSZ W8; lia|].
        split; [| split; [intros E; contradiction | intros _; reflexivity]].
        unfold gz_in_live. rewrite A0. destruct (gz_next_in g1); reflexivity.
      - destruct WNX as [(A0 & _) | (q & NX & Q0 & QA & QS)]; [contradiction|].
        exists q. split.
        + destruct g1. cbn in NX |- *. subst. reflexivity.
        + split; [clear - Q0; lia|]. split; [clear - QS; lia|].
          split; [| split; [intros _; exact NX | intros E; contradiction]].
          unfold gz_in_live. rewrite NX. replace (gz_avail_in g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact A1).
          reflexivity. }
    destruct GB as (q & EGB & Q0 & QA & LIVE1 & NXQ & Q00).
    rewrite LIVE1 in HLH, HHI, CIN. cbn [fst snd] in HLH, HHI, CIN.
     
    set (av := gz_avail_in g1) in *. set (n := gz_size g1) in *. set (off := q + av).
    assert (AV0 : 0 <= av) by (destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA
                                                & _); unfold gz_u32 in HA; clear - HA; lia).
    assert (NW : n = gz_want g1) by exact WSZ.
    assert (N8 : 8 <= n /\ 2 * n <= 8388640) by (clear - NW W8 W2; lia).
    assert (LSN : Z.of_nat (length s) = 2 * n) by (clear - LS NW; lia).
    assert (SPR : bv_unsigned sp < 2^64).
    { pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
      clear - R. lia. }
    assert (D48 : 48 <= GzVprintfSU.GZVPRINTF_DEPTH_U).
    { unfold GzVprintfSU.GZVPRINTF_DEPTH_U.
      pose proof (Z.le_max_r (Z.max GzWriteDSU.GZERROR_DEPTH_U GzVacateSU.GZVACATE_DEPTH_U)
                    (Z.max (Z.max GzWriteDSU.GZINIT_DEPTH_U GzWriteDSU.GZZERO_DEPTH_U)
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vsnprintf.VSN_DEPTH)) as M1.
      pose proof (Z.le_max_r (Z.max GzWriteDSU.GZINIT_DEPTH_U GzWriteDSU.GZZERO_DEPTH_U)
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vsnprintf.VSN_DEPTH) as M2.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vsnprintf.VSN_DEPTH in *. clear - M1 M2. lia. }
    assert (LO48 : 0 <= lo /\ lo + 48 <= bv_unsigned sp /\ ATOP <= lo) by (clear - HAL HLOD1 HATOP1 D48; lia).
    assert (SPB : bv_unsigned sp <= 2^47) by (clear - HSPB1 HB471; lia).
    assert (IAB : 0 < ia /\ ia + 2 * n <= ATOP) by (clear - HIA KP K2 HIN LSN; lia).
    assert (SEPK : forall a, ia <= a < ia + 2 * n -> ~ (p <= a < p + 248)).
    { intros a Ha. destruct (Hap b k (in_owned_in g1 b s Ein) Ek) as [H | H]; clear - H Ha HIA HIN LSN; lia. }
    assert (KIMG' : ia + 2 * n <= AddrUS.img_lo \/ AddrUS.img_hi <= ia) by (clear - KIMG HIA HIN LSN; lia).
    assert (PIMG : p + 248 <= AddrUS.img_lo \/ AddrUS.img_hi <= p).
    { destruct Hself as (ks & Hks & HA & HN).
      pose proof (RIM st1 (LB ++ LBL1) m1 ks HR1 (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks)))) as H.
      clear - H HA HN. lia. }
    assert (BLK0 : forall x, GzCallP.gz_in_blks (LB ++ LBL) x -> x < ATOP).
    { pose proof CPRE0 as ((HR0 & _) & _). intros x (kx & Hkx & Hx).
      destruct (RHB st (LB ++ LBL) m kx HR0 Hkx) as (_ & _ & H2). clear - Hx H2. lia. }
    pose proof pr_depth_vsn as DEPV.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vsnprintf.VSN_DEPTH in DEPV.
    assert (NIN : (if av =? 0 then ia else gz_ptr_val ia (gz_next_in g1)) = ia + q).
    { destruct (Z.eqb_spec av 0) as [A0 | A1]; [rewrite (Q00 A0); clear; lia|].
      rewrite (NXQ A1). reflexivity. }
     
    set (CS1 := [CB (Z.to_nat q) j1; CB (Z.to_nat (off - q)) (GzStateP.zbytes (gz_slice s q off));
                 CB (length s - Z.to_nat off) j2]).
    assert (CS1S : cells_size CS1 = length s).
    { unfold CS1. cbn [cells_size csize]. clear - Q0 QA HHI LSN AV0. unfold off in *. lia. }
    assert (CIN' : rw_cells psegsUS m1 ia CS1) by exact CIN.
    assert (LCS1 : length (cells_bytes CS1) = length s).
    { pose proof CIN' as [[HwC _] _]. rewrite (cells_bytes_length CS1 HwC). exact CS1S. }
    pose proof (pr_rw_byte m1 ia CS1 (Z.to_nat (off + n - 1)) CIN' ltac:(rewrite CS1S; clear - QA N8 LSN AV0 Q0; unfold off; lia))
      as CNB.
    rewrite Z2Nat.id in CNB by (clear - Q0 AV0 N8; unfold off; lia).
    set (b0 := nth (Z.to_nat (off + n - 1)) (cells_bytes CS1) (Z_to_bv 8 0)) in CNB.
     
    unfold gzv_bodyU. rewrite EGB. cbv zeta.
    set (gb := gz_set_next_in (GpBuf q) g1).
    lazymatch goal with
    | |- implM _ ?c ?s ?Q ?ms =>
        apply (implM_evt psegsUS c s Q (fun ms1 => implM psegsUS c s Q ms1) ms); [| intros ms1 H1; exact H1]
    end.
    lazymatch goal with
    | |- evt _ ?Q ?ms => apply (evt_cut psegsUS (fun ms1 => evt psegsUS Q ms1) Q ms); [| intros ms1 H1; exact H1]
    end.
    unfold gzv_msU.
    eapply (GzVprintfWalkUc.gzv_to_vsnprintf_machineU rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a1 c0 c1
              a1 c3 a2 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 p g1 pa ma ia oa nx st0 jk hw ef rs
              fn ni no ao pad1 pad2 zr1 zr2 b0); cbv zeta; rewrite ?NIN.
    - exact Ha0.
    - exact Hp.
    - clear - PSB HAT. lia.
    - exact Hc.
    - exact LP1.
    - exact LP2.
    - exact LZ1.
    - exact LZ2.
    - unfold av, n in *. clear - AV0 QA Q0 N8. lia.
    - unfold n in *. clear - N8. lia.
    - clear - IAB HAT N8. lia.
    - intros H. rewrite <- HIA. exact (C0 b s k Ein Ek H).
    - clear - IAB Q0. lia.
    - unfold av, n in *. clear - IAB QA Q0 N8 HAT. lia.
    - replace (ia + q + gz_avail_in g1 + gz_size g1 - 1) with (ia + (off + n - 1)) by (unfold off, av, n; lia).
      exact CNB.
    - destruct (Hap b k (in_owned_in g1 b s Ein) Ek) as [H | H]; [right | left];
        unfold av, n in *; clear - H HIA HIN LSN QA Q0 N8 AV0; lia.
    - exact HMI1.
    - intros a0' a1' a5' a6' a7' s1' m' Ha0' Ha1' Hs1' MU1 WM1 MI1' Hc1' NUL1.
      unfold off, av, n in *.
      set (D := ia + q + gz_avail_in g1).
      set (lov := bv_unsigned sp - GzVprintfSU.GZVPRINTF_DEPTH_U).
       
      assert (KW : forall a, 0 <= a < 2^64 -> ~ (p <= a < p + 248) -> ~ (D + gz_size g1 - 1 <= a < D + gz_size g1) ->
                 m' (wa a) = m1 (wa a)).
      { intros a Ha H1 H2. apply (pr_munch2 m1 m' _ _ _ _ a MU1 Ha); [clear - H1; lia | unfold D in H2; exact H2]. }
       
      assert (JC : rw_cells psegsUS m' D
                     [CB (S (Z.to_nat (gz_size g1 - 1)))
                        (firstn (Z.to_nat (gz_size g1 - 1)) (skipn (Z.to_nat (q + gz_avail_in g1)) (cells_bytes CS1))
                         ++ [Z_to_bv 8 0])]).
      { apply pr_snoc_cell.
        - pose proof (pr_rw_range m1 ia CS1 (Z.to_nat (q + gz_avail_in g1)) (Z.to_nat (gz_size g1 - 1)) CIN'
                        ltac:(rewrite CS1S; clear - QA Q0 N8 LSN AV0; lia)) as R.
          rewrite Z2Nat.id in R by (clear - Q0 AV0; lia).
          replace (ia + (q + gz_avail_in g1)) with D in R by (unfold D; lia).
          apply (rw_cells_agree psegsUS m1 m' _ _ R WM1). intros a Ha. cbn [cells_size csize] in Ha.
          apply KW; [unfold D in *; clear - Ha IAB HAT N8 Q0 QA AV0; lia | | unfold D in *; clear - Ha N8; lia].
          apply SEPK. unfold D in *. clear - Ha N8 Q0 QA AV0. lia.
        - rewrite Z2Nat.id by (clear - N8; lia). unfold D.
          replace (ia + q + gz_avail_in g1 + (gz_size g1 - 1)) with (ia + q + gz_avail_in g1 + gz_size g1 - 1)
            by (clear; lia).
          exact NUL1.
        - rewrite length_firstn, length_skipn, LCS1. clear - QA Q0 N8 LSN AV0. lia. }
      replace (S (Z.to_nat (gz_size g1 - 1))) with (Z.to_nat (gz_size g1)) in JC by (clear - N8; lia).
      set (junk := firstn (Z.to_nat (gz_size g1 - 1)) (skipn (Z.to_nat (q + gz_avail_in g1)) (cells_bytes CS1))
                   ++ [Z_to_bv 8 0]) in JC.
       
      assert (INFP : forall x, ia <= x < ia + 2 * gz_size g1 -> gzfp (Lof d1 LBL1) p g1 x).
      { intros x Hx. right. exists b, k.
        destruct IH1 as (ND1 & _ & _).
        destruct (GzZrC2b.in_not_other g1 b s ND1 Ein) as (Nself & _).
        split; [change (gz_blks g1) with (gz_self g1 :: gz_owned g1); right; exact (in_owned_in g1 b s Ein)|].
        split; [exact Nself|]. split; [exact Ek|]. clear - Hx HIA HIN LSN. lia. }
      assert (SPQ : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48)
        by (rewrite unsigned_lit; [reflexivity | clear - LO48 SPR; lia]).
       
      apply (evt_cut psegsUS
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vsnprintf3L.vsnprintf3_post
                  (Z_to_bv 64 (AddrUS.f_gzvprintf + 480)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp a0 s1' a2 w3
                  s4 s5 s6 s7 s8 s9 s10 s11 F1 D (gz_size g1) r (concat ps) junk lov cny m') _ _).
      + apply (HVSN (Z_to_bv 64 (AddrUS.f_gzvprintf + 480)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 s1'
                 a0' a1' a1 a2 a2 a5' a6' a7' a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m' D (gz_size g1) A VA
                 junk fmt slots args ps r lov cny); cbv zeta; rewrite ?SPQ.
        * apply GzErrorNullU.word_of_unsigned. rewrite Ha0'. reflexivity.
        * apply GzErrorNullU.word_of_unsigned. exact Ha1'.
        * exact Ha1.
        * exact Ha2.
        * exact JC.
        * apply (Frame.bytes_at_transport psegsUS _ m1 m' A _ FMT1 MU1).
          unfold F_fmt_fp_lib.zb. rewrite length_map. unfold Prelim.zlength in AST.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.STATIC_SPLIT in AST.
          cbn [Frame.disjoint_from]. unfold D.
          split; [destruct PIMG as [H | H]; [right | left]; clear - H A64 AST; lia|].
          split; [| exact I].
          destruct KIMG' as [H | H]; [right | left]; clear - H A64 AST Q0 QA N8 AV0; lia.
        * exact FMTB.
        * exact P1.
        * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.va_area in *.
          apply (Frame.bytes_at_transport psegsUS _ m1 m' VA _ VA1 MU1).
          cbn [Frame.disjoint_from]. unfold D.
          split; [right; clear - PSB LO48 SPVA; lia|]. split; [right; clear - IAB Q0 QA N8 AV0 LO48 SPVA; lia | exact I].
        * apply (HABR m1 m' (Lof d1 LBL1) p g1 (LB ++ LBL) sp tp _ D (gz_size g1) lov (bv_unsigned sp - 48) slots args
                   ARGS1 MU1).
          -- constructor; [split; [cbn; clear; lia | intros x Hx; left; cbn in Hx; clear - Hx; lia]|].
             constructor; [| constructor].
             split; [cbn; clear; lia|]. intros x Hx. cbn in Hx. apply INFP. unfold D in Hx.
             clear - Hx Q0 QA N8 AV0. lia.
          -- clear - N8. lia.
          -- intros x Hx. apply INFP. unfold D in Hx. clear - Hx Q0 QA N8 AV0. lia.
          -- unfold lov. clear - LO48 HLOD1. lia.
          -- clear. lia.
          -- clear - LO48. lia.
          -- exact BLK0.
        * exact PIECES.
        * exact STAR.
        * exact NOG.
        * destruct (stk_split psegsUS m1 lo lov (bv_unsigned sp - 48) STK1 ltac:(unfold lov; clear - LO48 HLOD1 DEPV; lia))
            as [_ STKv].
          apply (pr_stk_agree m1 m' _ _ STKv WM1). intros a Ha. apply KW.
          ++ unfold lov in Ha. clear - Ha LO48 SPR HLOD1. lia.
          ++ unfold lov in Ha. clear - Ha PSB LO48 HLOD1. lia.
          ++ unfold D, lov in *. clear - Ha IAB Q0 QA N8 AV0 LO48 HLOD1. lia.
        * unfold lov, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vsnprintf.VSN_DEPTH. clear - DEPV. lia.
        * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.GLOBALS_TOP, lov. clear - HAL LO48 HLOD1. lia.
        * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.ssp_cells in *. destruct SSP1 as [SA SB].
          split.
          -- apply (rw_cells_agree psegsUS m1 m' _ _ SA WM1). intros a Ha. cbn [cells_size csize] in Ha.
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_syscalls.got_ssp in Ha.
             apply KW; [clear - Ha; lia | destruct PIMG as [H | H]; clear - H Ha; lia |].
             unfold D. destruct KIMG' as [H | H]; clear - H Ha Q0 QA N8 AV0; lia.
          -- apply (rw_cells_agree psegsUS m1 m' _ _ SB WM1). intros a Ha. cbn [cells_size csize] in Ha.
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_syscalls.ssp_guard in Ha.
             apply KW; [clear - Ha; lia | destruct PIMG as [H | H]; clear - H Ha; lia |].
             unfold D. destruct KIMG' as [H | H]; clear - H Ha Q0 QA N8 AV0; lia.
        * exact MI1'.
        * exact HFRM1.
        * exact A64.
        * exact AST.
        * clear - N8. lia.
        * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.GLOBALS_TOP, D.
          destruct KIMG' as [H | H]; [right | left]; clear - H IAB Q0 QA N8 AV0; lia.
        * unfold D, lov. clear - IAB Q0 QA N8 AV0 LO48 HLOD1. lia.
        * clear - SPB LO48. lia.
        * clear - SPVA LO48. lia.
        * exact VA64.
      + intros ms2 POST2.
        destruct POST2 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & Ft & fc' & m2
                           & POST2).
        cbv zeta in POST2.
        destruct POST2 as (EMS & MU2 & WM2 & MI2 & FRM2 & FREG & STK2 & SSP2 & OUT2).
        subst ms2.
        rewrite SPQ in MU2, STK2.
         
        pose proof (HPR fmt args ps r PIECES) as RR.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.FmtFp.INT_MAX in RR.
        pose proof (Printf_sn2.printf_pieces2_length fmt args ps r PIECES) as RL.
         
        assert (KV : forall a, 0 <= a < 2^64 -> ~ (lov <= a < bv_unsigned sp - 48) -> ~ (D <= a < D + gz_size g1) ->
                   m2 (wa a) = m' (wa a)).
        { intros a Ha H1 H2. exact (pr_munch2 m' m2 _ _ _ _ a MU2 Ha H1 H2). }
        rewrite EGB in Hc1'.
        assert (Hc2 : rw_cells psegsUS m2 p
                        (gz_cells gb pa ma ia oa nx st0 jk hw ef rs fn (if gz_avail_in g1 =? 0 then ia else ni) no ao
                           pad1 pad2 zr1 zr2)).
        { apply (rw_cells_agree psegsUS m' m2 _ _ Hc1' WM2). intros a Ha.
          rewrite pr_cells_size in Ha. change (Z.of_nat 248) with 248 in Ha.
          apply KV; [clear - Ha PSB HAT; lia | unfold lov; clear - Ha PSB LO48 HLOD1; lia |].
          intros H. apply (SEPK a); [unfold D in H; clear - H Q0 QA N8 AV0; lia | exact Ha]. }
        assert (LJ0 : length (firstn (Z.to_nat (gz_size g1 - 1)) (skipn (Z.to_nat (q + gz_avail_in g1)) (cells_bytes CS1)))
                      = Z.to_nat (gz_size g1 - 1)).
        { rewrite length_firstn, length_skipn, LCS1. clear - QA Q0 N8 LSN AV0. lia. }
        assert (KR : 0 <= Z.min (Prelim.zlength (concat ps)) (gz_size g1 - 1) <= gz_size g1 - 1).
        { unfold Prelim.zlength. clear - N8. lia. }
        assert (KO : (Z.to_nat (Z.min (Prelim.zlength (concat ps)) (gz_size g1 - 1)) <= length (concat ps))%nat).
        { unfold Prelim.zlength. clear. lia. }
        pose proof (pr_vsn_nul m2 D (gz_size g1) _ (concat ps) _ OUT2 KR KO LJ0) as NUL2.
         
        set (mA := pr_mix D (D + gz_size g1) m' m2).
        set (W := fun a => (p + 136 <= a < p + 144) \/ (D <= a < D + gz_size g1)).
        assert (STK1' : stk psegsUS m' lo (bv_unsigned sp - 48)).
        { apply (pr_stk_agree m1 m' _ _ STK1 WM1). intros a Ha. apply KW.
          - clear - Ha LO48 SPR. lia.
          - clear - Ha PSB LO48. lia.
          - unfold D. clear - Ha IAB Q0 QA N8 AV0 LO48. lia. }
        assert (FRA : forall a, bv_unsigned sp - 48 <= a < bv_unsigned sp -> m2 (wa a) = m1 (wa a)).
        { intros a Ha. rewrite (KV a ltac:(clear - Ha LO48 SPR; lia) ltac:(clear - Ha; lia)
                                   ltac:(unfold D; clear - Ha IAB Q0 QA N8 AV0 LO48; lia)).
          apply KW; [clear - Ha LO48 SPR; lia | clear - Ha PSB LO48; lia | unfold D; clear - Ha IAB Q0 QA N8 AV0 LO48; lia]. }
        assert (HWB : forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL1) a).
        { intros a [Ha | Ha].
          - destruct Hself as (ks & Hks & HA & HN). exists ks.
            split; [apply in_or_app; right; exact (BMI _ _ _ _ Hks) | clear - Ha HA HN; lia].
          - exists k. split; [exact KIN | unfold D in Ha; clear - Ha HIA HIN LSN Q0 QA N8 AV0; lia]. }
        assert (STKa2 : stk psegsUS m2 lo (bv_unsigned sp - 48)).
        { apply (stk_merge psegsUS m2 lo lov (bv_unsigned sp - 48)); [| exact STK2 | unfold lov; clear - LO48 HLOD1 DEPV; lia].
          destruct (stk_split psegsUS m' lo lov (bv_unsigned sp - 48) STK1' ltac:(unfold lov; clear - LO48 HLOD1 DEPV; lia))
            as [STKa _].
          apply (pr_stk_agree m' m2 _ _ STKa WM2). intros a Ha. apply KV.
          - unfold lov in Ha. clear - Ha LO48 SPR DEPV. lia.
          - unfold lov in Ha. clear - Ha. lia.
          - unfold D. clear - Ha IAB Q0 QA N8 AV0 LO48. lia. }
        assert (STKf2 : stk psegsUS m2 (bv_unsigned sp - 48) (bv_unsigned sp)).
        { destruct (stk_split psegsUS m1 lo (bv_unsigned sp - 48) (bv_unsigned sp) HSTK1 ltac:(clear - LO48; lia))
            as [_ STKf].
          apply (pr_stk_agree m1 m2 _ _ STKf (Frame.wmono_trans psegsUS _ _ _ WM1 WM2)). exact FRA. }
        assert (LOC : cpost sp tp LB LBL1 (fun a => gzfp (Lof d1 LBL1) p g1 a) lo m1 st1 d1 m2 LBL1 fc' B).
        { apply (pr_local_cpost GzVprintfSU.GZVPRINTF_DEPTH_U GZV_T1_U m1 mA m2 st1 d1 LB LBL1 ra
                   (Z_to_bv 64 (AddrUS.f_gzvprintf + 480)) sp tp fc1 fc' lo B W).
          - exact D48.
          - exact CPRE1.
          - rewrite unsigned_lit; [reflexivity | clear; lia].
          - exact HWB.
          - intros a [Ha | Ha]; [left; clear - Ha; lia | apply INFP; unfold D in Ha; clear - Ha Q0 QA N8 AV0; lia].
          - intros x Hn. unfold mA. rewrite pr_mix_out by (intros H; apply Hn; right; exact H).
            apply MU1. cbn [Frame.outside].
            split; [intros H; apply Hn; left; exact H|]. split; [| exact I].
            intros H. apply Hn. right. unfold D. clear - H N8. lia.
          - apply pr_mix_wmono; [exact WM1 | exact (Frame.wmono_trans psegsUS _ _ _ WM1 WM2)].
          - apply pr_mix_meminv; [exact MI1' | exact MI2].
          - apply (pr_stk_agree m' mA _ _ STK1' (pr_mix_wmono D (D + gz_size g1) m' m' m2 (Frame.wmono_refl psegsUS m') WM2)).
            intros a Ha. unfold mA. apply pr_mix_out. rewrite wa_unsigned by (clear - Ha LO48 SPR; lia).
            unfold D. clear - Ha IAB Q0 QA N8 AV0 LO48. lia.
          - intros x Hx. cbn [Frame.outside] in Hx. destruct Hx as [Hx _]. unfold mA.
            destruct (Z_le_dec D (bv_unsigned x)) as [H1 | H1];
              [destruct (Z_lt_dec (bv_unsigned x) (D + gz_size g1)) as [H2 | H2]|].
            + rewrite pr_mix_in by (clear - H1 H2; lia). reflexivity.
            + rewrite pr_mix_out by (clear - H2; lia). apply MU2. cbn [Frame.outside].
              split; [unfold lov; exact Hx | split; [clear - H2; lia | exact I]].
            + rewrite pr_mix_out by (clear - H1; lia). apply MU2. cbn [Frame.outside].
              split; [unfold lov; exact Hx | split; [clear - H1; lia | exact I]].
          - apply pr_mix_wmono2. exact WM2.
          - exact MI2.
          - exact STKa2.
          - exact STKf2.
          - exact FRM2. }
         
        assert (KIB : forall a, ia <= a < ia + 2 * gz_size g1 -> ~ (D <= a < D + gz_size g1) -> m2 (wa a) = m1 (wa a)).
        { intros a Ha Hn.
          rewrite (KV a ltac:(clear - Ha IAB HAT N8; lia) ltac:(unfold lov; clear - Ha IAB LO48 HLOD1 N8; lia) Hn).
          apply KW; [clear - Ha IAB HAT N8; lia | apply SEPK; exact Ha | clear - Hn N8; lia]. }
        assert (P12 : rw_cells psegsUS m2 ia
                        [CB (Z.to_nat q) j1;
                         CB (Z.to_nat (q + gz_avail_in g1 - q)) (GzStateP.zbytes (gz_slice s q (q + gz_avail_in g1)))]).
        { pose proof CIN as C.
          change [CB (Z.to_nat q) j1; CB (Z.to_nat (q + gz_avail_in g1 - q)) (GzStateP.zbytes (gz_slice s q (q + gz_avail_in g1)));
                  CB (length s - Z.to_nat (q + gz_avail_in g1)) j2]
            with ([CB (Z.to_nat q) j1; CB (Z.to_nat (q + gz_avail_in g1 - q)) (GzStateP.zbytes (gz_slice s q (q + gz_avail_in g1)))]
                  ++ [CB (length s - Z.to_nat (q + gz_avail_in g1)) j2]) in C.
          apply rw_cells_app in C as [C _].
          apply (rw_cells_agree psegsUS m1 m2 _ _ C (Frame.wmono_trans psegsUS _ _ _ WM1 WM2)). intros a Ha.
          cbn [cells_size csize] in Ha. apply KIB; unfold D; clear - Ha Q0 QA AV0 N8; lia. }
        assert (R3C : rw_cells psegsUS m2 (D + gz_size g1)
                        [CB (length s - Z.to_nat (q + gz_avail_in g1 + gz_size g1))
                            (firstn (length s - Z.to_nat (q + gz_avail_in g1 + gz_size g1))
                               (skipn (Z.to_nat (q + gz_avail_in g1 + gz_size g1)) (cells_bytes CS1)))]).
        { pose proof (pr_rw_range m1 ia CS1 (Z.to_nat (q + gz_avail_in g1 + gz_size g1))
                        (length s - Z.to_nat (q + gz_avail_in g1 + gz_size g1)) CIN'
                        ltac:(rewrite CS1S; clear - Q0 QA AV0 N8 LSN; lia)) as R.
          rewrite Z2Nat.id in R by (clear - Q0 AV0 N8; lia).
          replace (ia + (q + gz_avail_in g1 + gz_size g1)) with (D + gz_size g1) in R by (unfold D; clear; lia).
          apply (rw_cells_agree psegsUS m1 m2 _ _ R (Frame.wmono_trans psegsUS _ _ _ WM1 WM2)). intros a Ha.
          cbn [cells_size csize] in Ha. apply KIB; unfold D in *; clear - Ha Q0 QA AV0 N8 LSN; lia. }
        lazymatch type of OUT2 with rw_cells _ _ _ ?cs => set (OUTCS := cs) in OUT2 end.
        assert (BLK2 : rw_cells psegsUS m2 ia
                         ([CB (Z.to_nat q) j1;
                           CB (Z.to_nat (q + gz_avail_in g1 - q)) (GzStateP.zbytes (gz_slice s q (q + gz_avail_in g1)))]
                          ++ OUTCS
                          ++ [CB (length s - Z.to_nat (q + gz_avail_in g1 + gz_size g1))
                                 (firstn (length s - Z.to_nat (q + gz_avail_in g1 + gz_size g1))
                                    (skipn (Z.to_nat (q + gz_avail_in g1 + gz_size g1)) (cells_bytes CS1)))])).
        { apply rw_cells_app. split; [exact P12|].
          replace (ia + Z.of_nat (cells_size [CB (Z.to_nat q) j1;
                                              CB (Z.to_nat (q + gz_avail_in g1 - q))
                                                (GzStateP.zbytes (gz_slice s q (q + gz_avail_in g1)))]))
            with D by (cbn [cells_size csize]; unfold D; clear - Q0 AV0; lia).
          apply rw_cells_app. split; [exact OUT2|].
          replace (D + Z.of_nat (cells_size OUTCS)) with (D + gz_size g1)
            by (unfold OUTCS; cbn [cells_size csize]; unfold Prelim.zlength; clear - N8; lia).
          exact R3C. }
         
        assert (EINB : gzv_inb gb = s) by (unfold gzv_inb; change (gz_in gb) with (gz_in g1); rewrite Ein; reflexivity).
        rewrite EINB.
        change (gzv_off (gz_next_in gb) + gz_avail_in gb) with (q + gz_avail_in g1).
        change (gz_size gb) with (gz_size g1).
        set (bs2 := gzv_splice (gzv_splice s (q + gz_avail_in g1 + gz_size g1 - 1) [0]) (q + gz_avail_in g1)
                      (firstn (Z.to_nat (Z.min r (gz_size g1 - 1))) (concat ps) ++ [0])).
        set (g' := gzv_set_inb bs2 gb).
        assert (RL' : r = Z.of_nat (length (concat ps))) by (rewrite RL; reflexivity).
        pose proof (pr_bs2 s (concat ps) q (gz_avail_in g1) (gz_size g1) r Q0 AV0 ltac:(clear - N8; lia)
                      ltac:(clear - QA N8 LSN; lia) ltac:(clear - RR; lia) RL') as BB.
        cbv zeta in BB. fold bs2 in BB.
        destruct BB as (BLEN & BSL & BSLR & BNUL & BBY).
        assert (BYO : Forall (fun c => 0 <= c < 256) (concat ps))
          by exact (HPB fmt args ps r PIECES FMTB (pr_args_bytes m _ p g _ sp tp slots args ARGS0)).
        assert (BY2 : Forall (fun c => 0 <= c < 256) bs2) by exact (BBY BS BYO).
        assert (EGP : g' = gz_set_in (Some (b, bs2)) gb)
          by (unfold g', gzv_set_inb; change (gz_in gb) with (gz_in g1); rewrite Ein; reflexivity).
        pose proof IH1 as (ND1 & _ & _).
        assert (BLKS' : gz_blks g' = gz_blks g1) by (rewrite EGP; exact (pr_set_in_blks gb b s bs2 Ein)).
         
        assert (LIVE' : gz_in_live g' = (q, q + gz_avail_in g1)).
        { rewrite EGP. unfold gz_in_live. cbn [gz_set_in gz_next_in gz_avail_in gb gz_set_next_in].
          destruct (Z.eqb_spec (gz_avail_in g1) 0) as [A0 | A1]; [rewrite (Q00 A0), A0; reflexivity | reflexivity]. }
        pose proof BLK2 as BLK2'. pose proof BLK2 as ((BW2 & _) & _).
        assert (BUFI : buf_ok psegsUS m2 (Lof d1 LBL1) (gz_in g') ia (fst (gz_in_live g')) (snd (gz_in_live g'))).
        { rewrite LIVE'. rewrite EGP. cbn [gz_set_in gz_in fst snd buf_ok].
          split; [exists k; split; [exact Ek|]; split; [exact HIA | rewrite BLEN; exact HIN]|].
          split; [clear - Q0 AV0; lia|]. split; [rewrite BLEN; clear - QA N8 LSN; lia|].
          exists j1, (cells_bytes OUTCS ++ firstn (length s - Z.to_nat (q + gz_avail_in g1 + gz_size g1))
                                             (skipn (Z.to_nat (q + gz_avail_in g1 + gz_size g1)) (cells_bytes CS1))).
          apply (pr_rebytes m2 ia _ _ BLK2').
          - pose proof CIN as ((CW & _) & _). cbn [cells_wf cell_wf] in CW. destruct CW as (LJ1 & LL1 & _).
            pose proof OUT2 as ((OW & _) & _). pose proof (cells_bytes_length OUTCS OW) as LO.
            cbn [cells_wf cell_wf]. rewrite BSL. split; [exact LJ1|]. split; [exact LL1|]. split; [| exact I].
            rewrite length_app, LO, length_firstn, length_skipn, LCS1, BLEN.
            unfold OUTCS. cbn [cells_size csize]. unfold Prelim.zlength. clear - Q0 QA AV0 N8 LSN. lia.
          - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite BSL. rewrite !app_nil_r. rewrite <- !app_assoc.
            reflexivity. }
        assert (IH1' : gz_in_heap (Lof d1 LBL1) g1 (LB ++ LBL1)).
        { destruct IH1 as (ND & HINh & HID). split; [exact ND|]. split; [|exact HID].
          intros bx Hbx. destruct (HINh bx Hbx) as (k0 & E0 & I0). exists k0.
          split; [exact E0 | apply in_or_app; right; exact I0]. }
        assert (WH' : gz_whandle psegsUS bmapS gz_defrep gz_infrep m2 d1 LBL1 p g').
        { split; [rewrite EGP; exact MD1|].
          split.
          { exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, (if gz_avail_in g1 =? 0 then ia else ni), no, ao, pad1, pad2,
              zr1, zr2.
            split; [rewrite EGP; exact Hself|].
            split; [rewrite EGP; exact Hc2|].
            split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
            split; [rewrite EGP; exact (pr_ranges_in gb b s bs2 (pr_ranges_next g1 (GpBuf q) Hrg) Ein BY2)|].
            split.
            { apply (pr_gzrest_in m1 m2 (Lof d1 LBL1) p g1 g' pa ma ia oa b s k Hrest Hap ND1
                       (Frame.wmono_trans psegsUS _ _ _ WM1 WM2) Ein Ek);
                [rewrite EGP; reflexivity | rewrite EGP; reflexivity | rewrite EGP; reflexivity | rewrite EGP; reflexivity
                | rewrite EGP; reflexivity | rewrite EGP; reflexivity | rewrite EGP; reflexivity | rewrite EGP; reflexivity
                | | | intros _; exact BUFI].
              - intros a Ha Hns Hnk.
                assert (AB : 0 <= a < ATOP /\ ~ (p + 136 <= a < p + 144) /\ ~ (ia <= a < ia + 2 * gz_size g1)).
                { destruct Ha as [Hst | (b' & k' & Hb' & Hk' & Hr)].
                  - unfold gz_state_w in Hns. split; [clear - Hst PSB; lia|]. split; [clear - Hns; lia|].
                    intros Hin. exact (SEPK a Hin Hst).
                  - destruct (proj1 (proj2 IH1') b'
                                ltac:(change (gz_blks g1) with (gz_self g1 :: gz_owned g1); right; exact Hb'))
                      as (k'' & E'' & I'').
                    rewrite Hk' in E''. injection E'' as <-.
                    destruct (RHB st1 (LB ++ LBL1) m1 k' HR1 I'') as (K'0 & _ & K'2).
                    pose proof (Hap b' k' Hb' Hk') as HAP'.
                    split; [clear - Hr K'0 K'2; lia|]. split; [clear - Hr HAP'; lia|].
                    clear - Hnk Hr HIA HIN LSN. lia. }
                destruct AB as (AB0 & AB1 & AB2).
                rewrite (KV a ltac:(clear - AB0 HAT; lia) ltac:(unfold lov; clear - AB0 LO48 HLOD1; lia)
                           ltac:(unfold D; clear - AB2 Q0 QA AV0 N8; lia)).
                apply (pr_munch2 m1 m' _ _ _ _ a MU1); [clear - AB0 HAT; lia | exact AB1 |].
                clear - AB2 Q0 QA AV0 N8. lia.
              - intros b' k' Hb' Nb Hk'.
                exact (pr_owned_disj st1 (LB ++ LBL1) m1 (Lof d1 LBL1) g1 b' b k' k HR1 IH1'
                         ltac:(change (gz_blks g1) with (gz_self g1 :: gz_owned g1); right; exact Hb')
                         ltac:(change (gz_blks g1) with (gz_self g1 :: gz_owned g1); right; exact (in_owned_in g1 b s Ein))
                         Nb Hk' Ek). }
            split.
            { intros HBF. exfalso. rewrite EGP in HBF. unfold gz_bufs in HBF.
              change (gz_size (gz_set_in (Some (b, bs2)) gb)) with (gz_size g1) in HBF.
              rewrite (proj2 (Z.eqb_neq _ _) SZ1) in HBF. discriminate HBF. }
            split; [rewrite EGP; exact Hmd|].
            unfold gz_apart, gz_owned. rewrite BLKS'. exact Hap. }
          split; [rewrite EGP; exact HV1|].
          split.
          { split.
            - rewrite EGP.
              assert (ZL2 : GzWrite_m.zlen bs2 = 2 * gz_want g1) by (unfold GzWrite_m.zlen; rewrite BLEN; exact LS).
              assert (INOK : GzCompRunPf.in_okv (GpBuf q) (gz_avail_in g1) (gz_want g1) (gz_size g1)).
              { unfold GzCompRunPf.in_okv. destruct (Z.eqb_spec (gz_avail_in g1) 0) as [A0 | A1].
                - left. split; [exact A0|]. right. exists q. split; [reflexivity|]. rewrite (Q00 A0). clear - W8. lia.
                - right. exists q. split; [reflexivity|]. clear - Q0 QA A1 AV0. lia. }
              exact (pr_wokw_out g1 b s bs2 (GpBuf q) W1 SZ1 Ein ZL2 BY2 INOK).
            - intros _. exists b, bs2, k. split; [rewrite EGP; reflexivity|]. split; [exact Ek|].
              pose proof (pr_get136 m2 p gb pa ma ia oa nx st0 jk hw ef rs fn (if gz_avail_in g1 =? 0 then ia else ni)
                            no ao pad1 pad2 zr1 zr2 Hc2) as G.
              change (gz_avail_in gb) with (gz_avail_in g1) in G. change (gz_next_in gb) with (GpBuf q) in G.
              assert (V : (if gz_avail_in g1 =? 0 then (if gz_avail_in g1 =? 0 then ia else ni) else gz_ptr_val ia (GpBuf q))
                          = gz_ptr_val (blk_addr k) (gz_next_in g')).
              { rewrite EGP. change (gz_next_in (gz_set_in (Some (b, bs2)) gb)) with (GpBuf q). rewrite HIA.
                cbn [gz_ptr_val].
                destruct (Z.eqb_spec (gz_avail_in g1) 0) as [A0 | A1]; [rewrite (Q00 A0); clear; lia | reflexivity]. }
              rewrite V in G. exact G. }
          unfold gz_in_heap. rewrite BLKS'. exact IH1. }
         
        pose proof CPRE0 as ((_ & LR0 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDS0 & _))).
        assert (WM12 : Frame.wmono psegsUS m1 m2) by exact (Frame.wmono_trans psegsUS _ _ _ WM1 WM2).
        assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp - 48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { apply (rw_cells_agree psegsUS m1 m2 _ _ FR WM12). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
          apply FRA. clear - Ha. lia. }
        assert (FPE : forall a, gzfp (Lof d1 LBL1) p g' a <-> gzfp (Lof d1 LBL1) p g1 a).
        { intros a. unfold gzfp. rewrite BLKS', EGP. reflexivity. }
        destruct (pr_keeps_refl d1 LBL1 (fun a => gzfp (Lof d1 LBL1) p g1 a)) as (BKr & LKr & OKr).
        apply (GzVprintfWalkUc.gzv_after_vsnprintf_machineU (Z_to_bv 64 (AddrUS.f_gzvprintf + 480))
                 (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0' t1' t2' a0 s1' (Z_to_bv 64 r) b1 b2 b3 b4 b5 b6 b7 a2 w3
                 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' Ft fc' m2 p gb pa ma ia oa nx st0 jk hw ef rs fn
                 (if gz_avail_in g1 =? 0 then ia else ni) no ao pad1 pad2 zr1 zr2 r D (Z_to_bv 8 0)).
        * exact Ha0.
        * exact Hp.
        * clear - PSB HAT. lia.
        * exact Hc2.
        * exact LP1.
        * exact LP2.
        * exact LZ1.
        * exact LZ2.
        * change (gz_size gb) with (gz_size g1). clear - N8. lia.
        * rewrite unsigned_lit; [reflexivity | clear - RR; lia].
        * clear - RR. lia.
        * exact Hs1'.
        * unfold D. clear - IAB Q0 AV0. lia.
        * change (gz_size gb) with (gz_size g1). unfold D. clear - IAB Q0 QA N8 AV0 HAT. lia.
        * change (gz_size gb) with (gz_size g1). exact NUL2.
        * exact MI2.
        *  
          intros HZ a1'' a2'' a3'' Ha3.
          change (gz_size gb) with (gz_size g1) in HZ.
          cbv beta.
          lazymatch goal with |- context [if ?c then ZIface.sret _ else _] => assert (CT : c = true) end.
          { destruct HZ as [H0 | [H1 | H2]].
            - rewrite H0. reflexivity.
            - apply orb_true_iff. left. apply orb_true_iff. right. apply Z.leb_le. exact H1.
            - exfalso. apply H2. first [reflexivity | vm_compute; reflexivity]. }
          rewrite CT. cbv iota.
          apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d1 st1 _ _)).
          apply implM_ret.
          apply (GzVprintfWalkUa2.gzv_epilogue_machineU (Z_to_bv 64 (AddrUS.f_gzvprintf + 480)) sp gp tp t0' t1' t2' a0
                   s1' (Z_to_bv 64 r) a1'' a2'' a3'' b4 b5 b6 b7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' ra s0 s1 s2
                   s3 j Ft fc' m2 lo);
            [exact FR2 | exact STKa2 | exact (proj1 LO48) | exact (proj1 (proj2 LO48)) | exact SPB | exact MI2 |].
          intros _.
          assert (E3 : a3'' = Z_to_bv 64 0) by (apply bv_eq; rewrite Ha3, unsigned_lit_wrap; reflexivity).
          subst a3''.
          destruct (pr_close sp tp LB LBL LBL1 LBL1 lo B p m m1 m2 st1 st1 d d1 d1 fc1 fc' g g1
                      (fun a => gzfp (Lof d1 LBL1) p g1 a) CP1 BK1 LK1 ED1 IDS0 LR0 LOC BKr LKr OKr AL1
                      (fun a H => or_introl H)) as (CPf & BKf & LKf).
          destruct (pr_weaken sp tp LB LBL LBL1 lo B m m2 st1 d d1 fc' (fun a => gzfp (Lof d LBL) p g a)
                      (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d1 LBL1) p g' a) CPf BKf (fun a H => or_introl H))
            as (CPw & BKw).
          unfold GzVprintfSU.gzv_postU.
          exists t0', t1', t2', a1'', a2'', (Z_to_bv 64 0), b4, b5, b6, b7, t3', t4', t5', t6', Ft, fc', m2, LBL1.
          split; [reflexivity|]. split; [first [exact CPf | exact CPw]|]. split; [first [exact BKf | exact BKw]|].
          split; [exact LKf|]. exact (pr_ahandle m2 d1 LBL1 p g' WH').
        *  
          intros R0 RS B0 a1'' a2''.
          change (gz_size gb) with (gz_size g1) in RS.
          cbv beta.
          lazymatch goal with |- context [if ?c then ZIface.sret _ else _] => assert (CF : c = false) end.
          { rewrite BNUL.
            rewrite (proj2 (Z.eqb_neq r 0) ltac:(clear - R0; lia)), (proj2 (Z.ltb_ge r 0) ltac:(clear - R0; lia)),
              (proj2 (Z.leb_gt (gz_size g1) r) RS).
            reflexivity. }
          rewrite CF. cbv iota.
          assert (G'f : gz_next_in g' = GpBuf q /\ gz_avail_in g' = gz_avail_in g1 /\ gz_size g' = gz_size g1
                        /\ gz_want g' = gz_want g1 /\ gz_in g' = Some (b, bs2) /\ gz_self g' = gz_self g1).
          { rewrite EGP. repeat (split; [reflexivity|]). reflexivity. }
          destruct G'f as (GN & GA & GS & GW & GI & GSF).
           
          assert (ARGS2 : ARGS m2 (Lof d1 LBL1) p g1 (LB ++ LBL) sp tp slots args).
          { assert (ARGSm : ARGS m' (Lof d1 LBL1) p g1 (LB ++ LBL) sp tp slots args).
            { apply (HAKP m1 m' (Lof d1 LBL1) p g1 (LB ++ LBL) sp tp
                       [(p + 136, p + 144); (ia + q + gz_avail_in g1 + gz_size g1 - 1, ia + q + gz_avail_in g1 + gz_size g1)]
                       lov lov slots args ARGS1).
              - intros x Hx. apply MU1. cbn [Frame.outside] in Hx |- *. destruct Hx as [_ Hx]. exact Hx.
              - constructor; [split; [cbn; clear; lia | intros x Hx; left; cbn in Hx; clear - Hx; lia]|].
                constructor; [| constructor].
                split; [cbn; clear; lia|]. intros x Hx. cbn in Hx. apply INFP. clear - Hx Q0 QA N8 AV0. lia.
              - unfold lov. clear - LO48 HLOD1. lia.
              - unfold lov. clear - D48. lia.
              - clear - LO48. lia.
              - exact BLK0. }
            apply (HAKP m' m2 (Lof d1 LBL1) p g1 (LB ++ LBL) sp tp [(D, D + gz_size g1)] lov (bv_unsigned sp - 48)
                     slots args ARGSm MU2).
            - constructor; [| constructor]. split; [cbn; clear - N8; lia|].
              intros x Hx. cbn in Hx. apply INFP. unfold D in Hx. clear - Hx Q0 QA N8 AV0. lia.
            - unfold lov. clear - LO48 HLOD1. lia.
            - clear. lia.
            - clear - LO48. lia.
            - exact BLK0. }
          assert (ARGS2' : ARGS m2 (Lof d1 LBL1) p g' (LB ++ LBL) sp tp slots args)
            by exact (pr_args_fp m2 (Lof d1 LBL1) p g1 g' (LB ++ LBL) sp tp slots args BLKS' GSF ARGS2).
           
          assert (FMT2 : bytes_at psegsUS m2 A (F_fmt_fp_lib.zb fmt)).
          { assert (FMTm : bytes_at psegsUS m' A (F_fmt_fp_lib.zb fmt)).
            { apply (Frame.bytes_at_transport psegsUS _ m1 m' A _ FMT1 MU1).
              unfold F_fmt_fp_lib.zb. rewrite length_map. unfold Prelim.zlength in AST.
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.STATIC_SPLIT in AST.
              cbn [Frame.disjoint_from]. unfold D.
              split; [destruct PIMG as [H | H]; [right | left]; clear - H A64 AST; lia|].
              split; [| exact I].
              destruct KIMG' as [H | H]; [right | left]; clear - H A64 AST Q0 QA N8 AV0; lia. }
            apply (Frame.bytes_at_transport psegsUS _ m' m2 A _ FMTm MU2).
            unfold F_fmt_fp_lib.zb. rewrite length_map. unfold Prelim.zlength in AST.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.STATIC_SPLIT in AST.
            cbn [Frame.disjoint_from]. unfold D, lov.
            split; [left; clear - A64 AST LO48 HLOD1 HAL; lia|].
            split; [| exact I].
            destruct KIMG' as [H | H]; [right | left]; clear - H A64 AST Q0 QA N8 AV0; lia. }
          assert (VA2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.va_area m2 VA slots).
          { pose proof VA1 as V.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.va_area in V |- *.
            assert (Vm := Frame.bytes_at_transport psegsUS _ m1 m' VA _ V MU1).
            apply (Frame.bytes_at_transport psegsUS _ m' m2 VA _ (Vm ltac:(cbn [Frame.disjoint_from]; unfold D;
                     split; [right; clear - PSB LO48 SPVA; lia|];
                     split; [right; clear - IAB Q0 QA N8 AV0 LO48 SPVA; lia | exact I])) MU2).
            cbn [Frame.disjoint_from]. unfold D.
            split; [right; clear - LO48 SPVA; lia|]. split; [right; clear - IAB Q0 QA N8 AV0 LO48 SPVA; lia | exact I]. }
           
          destruct (pr_trans2 sp tp LB LBL LBL1 LBL1 _ (fun a => gzfp (Lof d1 LBL1) p g1 a) lo B m m1 m2 st1 st1 d d1 d1
                      fc1 fc' CP1 BK1 LK1 LOC BKr LKr OKr AL1 IDS0 LR0) as (CPc & BKc & LKc).
          assert (XI : forall a, ((gzfp (Lof d LBL) p g a \/ gzfp (Lof d1 LBL1) p g1 a) \/ gzfp (Lof d1 LBL1) p g1 a) ->
                         gzfp (Lof d LBL) p g a \/ gzfp (Lof d1 LBL1) p g' a).
          { intros a [[H | H] | H]; [left; exact H | right; exact (proj2 (FPE a) H) | right; exact (proj2 (FPE a) H)]. }
          destruct (pr_weaken sp tp LB LBL LBL1 lo B m m2 st1 d d1 fc' _
                      (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d1 LBL1) p g' a) CPc BKc XI) as (CPm & BKm).
           
          assert (U12 : forall x : word, ~ (bv_unsigned sp - GzVprintfSU.GZVPRINTF_DEPTH_U <= bv_unsigned x < bv_unsigned sp) ->
                          ~ W (bv_unsigned x) -> m2 x = m1 x).
          { intros x Hs Hn. transitivity (m' x).
            - apply MU2. cbn [Frame.outside]. split; [unfold lov; clear - Hs; lia|]. split; [| exact I].
              intros H. apply Hn. right. exact H.
            - apply MU1. cbn [Frame.outside]. split; [intros H; apply Hn; left; exact H|]. split; [| exact I].
              intros H. apply Hn. right. unfold D. clear - H N8. lia. }
          assert (CPRE2 : cpre GzVprintfSU.GZVPRINTF_DEPTH_U GZV_T1_U m2 st1 d1 LB LBL1 ra sp tp fc' lo B).
          { apply (pr_same_preU GzVprintfSU.GZVPRINTF_DEPTH_U GZV_T1_U GZV_T1_U m1 m2 st1 d1 LB LBL1 ra sp tp fc1 fc' lo B W
                     ltac:(clear - D48; lia) (Z.le_refl _) CPRE1 FRM2 HWB U12 WM12 MI2).
            apply (stk_merge psegsUS m2 lo (bv_unsigned sp - 48) (bv_unsigned sp)); [exact STKa2 | exact STKf2 | clear - LO48; lia]. }
          apply (CONT (Z_to_bv 64 (AddrUS.f_gzvprintf + 480)) t0' t1' t2' (Z_to_bv 64 r) a1'' a2'' b3 b4 b5 b6 b7 s1' a2 w3
                   t3' t4' t5' t6' Ft fc' m2 st1 d1 LBL1 g').
          -- unfold gzv_midU. cbv zeta.
             split; [exists j; exact FR2|]. split; [exact STKa2|]. split; [exact WH'|]. split; [rewrite GS; exact SZ1|].
             split; [exact CPm|]. split; [exact BKm|]. split; [exact LKc|].
             split; [exact SCH1|]. split; [exact CFG1|]. split; [exact CPRE2|].
             split; [exact FMT2|]. split; [exact VA2|]. split; [exact ARGS2'|]. split; [exists cny; exact SSP2|].
             split; [rewrite EGP; exact PB1|]. split; [intros HR; rewrite EGP; exact (LOW1 HR)|].
             split; [intros a Ha; exact (ED1 a (proj1 (FPE a) Ha))|].
             exact AL1.
          -- rewrite unsigned_lit; [reflexivity | clear - RR; lia].
          -- exact R0.
          -- rewrite GS. exact RS.
          -- exists q. split; [exact GN|]. rewrite GA, GS, GW. split; [exact Q0|]. split; [exact QA|].
             split; [clear - QA RS NW; lia|].
             intros b0' s0' k0' Ein2 Ek2. rewrite GI in Ein2. injection Ein2 as <- <-.
             rewrite Ek in Ek2. injection Ek2 as <-.
             rewrite HIA.
             pose proof BLK2' as BB. unfold OUTCS in BB.
             assert (KK : Z.min (Prelim.zlength (concat ps)) (gz_size g1 - 1) = r) by (rewrite <- RL; clear - RS; lia).
             rewrite KK in BB.
             exists j1, (Z_to_bv 8 0 :: skipn (Z.to_nat r) (skipn 1 junk)
                         ++ firstn (length s - Z.to_nat (q + gz_avail_in g1 + gz_size g1))
                              (skipn (Z.to_nat (q + gz_avail_in g1 + gz_size g1)) (cells_bytes CS1))).
             apply (pr_rebytes m2 ia _ _ BB).
             ++ pose proof BB as ((BWB & _) & _). cbn [cells_wf cell_wf app] in BWB.
                destruct BWB as (L1 & L2 & L3 & L4 & L5 & L6 & _).
                cbn [cells_wf cell_wf]. rewrite (BSLR RS).
                split; [exact L1|]. split; [| split; [| exact I]].
                ** unfold GzStateP.zbytes, F_fmt_fp_lib.zb in L2, L3 |- *. rewrite length_map, length_app.
                   rewrite length_map in L2, L3. clear - L2 L3 Q0 AV0 R0. lia.
                ** cbn [length]. rewrite length_app, L5, L6, BLEN. clear - LSN QA Q0 AV0 RS R0 N8. lia.
             ++ rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite (BSLR RS).
                unfold GzStateP.zbytes, F_fmt_fp_lib.zb. rewrite map_app. rewrite !app_nil_r. rewrite <- !app_assoc.
                reflexivity.
  Qed.
End GzVprintfPrintfU.
