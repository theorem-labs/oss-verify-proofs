(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzqS GzqM GzqLeaf SysState ZHooksS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen BudLift BlkLift OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS GzRdDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model P_u16_u64 P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqRun GzRunNoWf GzReadFuel GzReadM GzReadRun GzCloseRunS GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzqStmtPS GzCallP GzCallConcP SchedRepS ZliftSRefileP ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzLocaleP flag_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP GzArmCallPf GzRefileMachS HStoreKitS GzRdOpsNrP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A37_proof S_A18_H S_A18_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsCFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzqLocalsP.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS report_siteGPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A40 S_TAIL_REPORT S_TAIL_REPORT_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP GzRdRunWP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdRunW GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPd GzReadDecompBPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel GzBoundS GzBoundS_proof GzRdStepS GzRdStepPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk GzArmRdF2 GzRdErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeepLoad GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzRdOpsM GzBytesS GzBytesL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A38_proof GzArmCallBufP GzRefileMachBufP GzqArmLibP S_A40_bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From stdpp Require base.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A40_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma fread_bytes40 : forall (g : GzStateS.gzst) (gh : ZHooksS.zgS) size nitems r bytes g' gh' (fuel sf ff : nat),
  GzRdDinvS.rd_entry g -> GzStateS.gz_bytes_ok g -> GzReadM.gz_rhinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzRdOpsM.gzfread_m StrError.strerror_m (fun G => @GzErrorS.gz_error_h G)
    (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
    (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)
    (ZHooksS.hooksS ZHooksD.G0) fuel sf ff size nitems g gh = Prog.MRet ((r, bytes, g'), gh') ->
  Forall (fun b => 0 <= b < 256) bytes.
Proof.
  intros g gh size nitems r bytes g' gh' fuel sf ff ENT GB RH SW E.
  exact (proj1 (S_A40_bytes.fread40 GzReadM.GZ_RD_FUEL fuel sf ff size nitems
                  g (S_A40_bytes.rb_entry40 g ENT GB RH) gh (r, bytes, g') gh' (GzBytesL.sys_wf_s_bytes _ SW) E)).
Qed.

 
Lemma flagD_steps40 : forall d : DS, d_steps (snd (PA_model.flagD d)) = d_steps d.
Proof.
  intros d. unfold PA_model.flagD, PA_model.flag_refill. destruct (d_nbits d =? 0); [| reflexivity].
  unfold A26D.u8D. destruct (Z.leb_spec (d_fe d) (d_pc d)); reflexivity.
Qed.

 
Lemma nth_set_nth_same40 {A : Type} : forall (l : list A) i v d, (i < length l)%nat -> nth i (set_nth i l v) d = v.
Proof. induction l as [|x l IH]; intros i v d H; cbn in H; [lia|]. destruct i; cbn; [reflexivity|]. apply IH; lia. Qed.
Lemma nth_set_nth_other40 {A : Type} : forall (l : list A) i j v d, j <> i -> nth j (set_nth i l v) d = nth j l d.
Proof.
  induction l as [|x l IH]; intros i j v d H; [destruct i; reflexivity|].
  destruct i, j; cbn; try reflexivity; try (exfalso; lia). apply IH; lia.
Qed.

 
Lemma prelro_sc40 : forall len, 0 <= len <= 32769 ->
  forall m1 m2 : mem, prelro_cells0 m1 ->
    (forall x : word, ~ GzReadP.in_buf S_SC_IO len (bv_unsigned x) -> m2 x = m1 x) -> prelro_cells0 m2.
Proof.
  intros len HL m1 m2 P1 EQ a Ha. rewrite EQ; [exact (P1 a Ha)|].
  unfold GzReadP.in_buf. unfold PRELRO_LO, PRELRO_HI in Ha.
  rewrite unsigned_lit by lia.
  unfold S_SC_IO in *. lia.
Qed.



Local Open Scope dmd_scope.
Definition tail40 (ovb : bool) (szv niv r : Z) (bytes : list Z) (g1 : GzStateS.gzst) : MD PState bptr DslZlibS.zt DslZlibS.zobj Z :=
  znote ps_so set_so_ps
    (DslBytes.s "gz_fread size=" ++ udecZ (if ovb then 0 else szv) ++ DslBytes.s " n=" ++ udecZ (if ovb then 0 else niv)
     ++ DslBytes.s " ov=" ++ sdecZ (if ovb then 1 else 0) ++ DslBytes.s " rc=" ++ udecZ r ++ DslBytes.s " err="
     ++ sdecZ (GzRdArmsS.gz_errS g1) ++ DslBytes.s " eof=" ++ sdecZ (GzRdArmsS.gz_eofS g1) ++ [10]) ;;;
  (if negb ovb && (0 <? r) then zreport ps_so set_so_ps (DslBytes.s "  data") 0 (firstn (Z.to_nat (r * szv)) bytes)
   else ret tt) ;;;
  ret (if (r =? 0) && (ovb || negb (szv =? 0) && negb (niv =? 0)) && negb (GzRdArmsS.gz_errS g1 =? Z_OK)
          && negb (GzRdArmsS.gz_errS g1 =? Z_BUF_ERROR)
       then DSL_LIBERR else DSL_OK).
Local Close Scope dmd_scope.

 
Lemma set_nth_self40 : forall {A : Type} (l : list A) n d, (n < length l)%nat -> set_nth n l (nth n l d) = l.
Proof. intros A l. induction l as [|x l IH]; intros [|n] d H; cbn in *; try lia; try reflexivity. f_equal. apply IH. lia. Qed.
Lemma sd_h_self40 : forall d : DS, sd_h d (d_h d) = d.
Proof. intros d. destruct d. reflexivity. Qed.



Lemma zliftS_ext40 : forall {A} (garb : Z -> Z -> Z) (m1 m2 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d : DS),
  m1 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = m2 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) ->
  @ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m1 d = @ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m2 d.
Proof.
  intros A garb m1 m2 d E. unfold ZHooksS.zliftS.
  match goal with |- bindD _ ?K1 d = bindD _ ?K2 d => change (K1 d d = K2 d d) end.
  cbv beta. rewrite E. reflexivity.
Qed.

 
Lemma sbind_ret40 : forall {St A B : Type} (m : ZIface.SM St A) (k : A -> ZIface.SM St B) (s : St) x,
  ZIface.sbind m k s = Prog.MRet x -> exists a s1, m s = Prog.MRet (a, s1) /\ k a s1 = Prog.MRet x.
Proof.
  intros St A B m k s x H. unfold ZIface.sbind in H.
  destruct (m s) as [[a s1]| | |]; cbn in H; [exists a, s1; split; [reflexivity| exact H]| discriminate..].
Qed.



Lemma fread_res40 : forall strerror_m gz_error_h gz_look_m gz_decomp_m (G : Type) (hk : ZHooksS.gzhooks G) (fu sf ff : nat)
    (size nitems : Z) (g : GzStateS.gzst) (gh : G) (r : Z) (bytes : list Z) (g' : GzStateS.gzst) (gh' : G),
  0 <= size ->
  @GzRdOpsM.gzfread_m strerror_m gz_error_h gz_look_m gz_decomp_m G hk fu sf ff size nitems g gh
    = Prog.MRet ((r, bytes, g'), gh') ->
  0 <= r /\ r * size <= Z.of_nat (length bytes) /\ (size = 0 -> r = 0).
Proof.
  intros strerror_m gz_error_h gz_look_m gz_decomp_m G hk fu sf ff size nitems g gh r bytes g' gh' S0 H.
  unfold GzRdOpsM.gzfread_m in H.
  repeat (cbv zeta beta in H; first
    [ match type of H with (if ?b then _ else _) _ = _ => destruct b end
    | apply sbind_ret40 in H; destruct H as (? & ? & _ & H)
    | match type of H with ZIface.sret _ _ = _ => unfold ZIface.sret in H end ]).
  all: injection H; intros; subst.
  all: try (cbn [length Z.of_nat]; split; [lia| split; [lia| intros; reflexivity]]).
  all: destruct (Z.eq_dec size 0) as [Z0|Z0];
       [ subst size; rewrite !Z.div_0_r; split; [lia| split; [lia| intros; reflexivity]]
       | split; [apply Z.div_pos; lia|];
         split; [rewrite Z.mul_comm; apply Z.mul_div_le; lia| intros E; contradiction] ].
Qed.

 
Lemma rw_cells_CB_prefix40 : forall (m : mem) A N (bs : list byte) k, rw_cells psegsS m A [CB N bs] -> (k <= N)%nat ->
  rw_cells psegsS m A [CB k (firstn k bs)].
Proof.
  intros m A N bs k [[Hwf HB] HW] K. cbn in Hwf. destruct Hwf as [L _].
  cbn [cells_bytes cbytes app] in HB. rewrite app_nil_r in HB.
  apply rw_cells_of_parts.
  - cbn. split; [rewrite length_firstn; lia| exact I].
  - cbn [cells_bytes cbytes app]. rewrite app_nil_r.
    pose proof (bytes_at_slice psegsS m A bs 0 k HB ltac:(lia)) as H. cbn [skipn] in H.
    replace (A + Z.of_nat 0) with A in H by lia. exact H.
  - eapply (wr_at_sub psegsS m A); [exact HW| lia| cbn [cells_size csize]; lia].
Qed.

 
Lemma u8ro_of_buf40 : forall (m : mem) A (zs : list Z) k,
  rw_cells psegsS m A [CB (length zs) (map (Z_to_bv 8) zs)] -> (k <= length zs)%nat ->
  u8ro psegsS m A (F_fmt_fp_lib.zb (firstn k zs)).
Proof.
  intros m A zs k [[_ HB] _] K. cbn [cells_bytes cbytes app] in HB. rewrite app_nil_r in HB.
  pose proof (bytes_at_slice psegsS m A (map (Z_to_bv 8) zs) 0 k HB ltac:(rewrite length_map; lia)) as H.
  cbn [skipn] in H. replace (A + Z.of_nat 0) with A in H by lia.
  unfold u8ro, F_fmt_fp_lib.zb. rewrite <- firstn_map. exact H.
Qed.

 
Definition FMT40 : list Z := str "gz_fread size=%lu n=%lu ov=%d rc=%lu err=%d eof=%d" ++ [10; 0].
Definition line40 (sz n ov r e f : Z) : list Z :=
  s"gz_fread size=" ++ udecZ sz ++ s" n=" ++ udecZ n ++ s" ov=" ++ sdecZ ov ++ s" rc=" ++ udecZ r ++ s" err=" ++ sdecZ e
  ++ s" eof=" ++ sdecZ f ++ [10].
Lemma line_renders40 : forall sz n ov r e f, 0 <= sz < 2^64 -> 0 <= n < 2^64 -> -2^31 <= ov < 2^31 -> 0 <= r < 2^64 ->
  -2^31 <= e < 2^31 -> -2^31 <= f < 2^31 ->
  renders FMT40 [PA_lu sz; PA_lu n; PA_i ov; PA_lu r; PA_i e; PA_i f] (line40 sz n ov r e f).
Proof. intros sz n ov r e f R1 R2 R3 R4 R5 R6. unfold FMT40, line40. pp_line; try reflexivity. Qed.
Lemma line40_len : forall sz n ov r e f, 1 <= zlength (line40 sz n ov r e f) <= 239.
Proof.
  intros sz n ov r e f.
  pose proof (PA_model.udecZ_length sz) as L1. pose proof (PA_model.udecZ_length n) as L2.
  pose proof (PA_model.sdecZ_length ov) as L3. pose proof (PA_model.udecZ_length r) as L4.
  pose proof (PA_model.sdecZ_length e) as L5. pose proof (PA_model.sdecZ_length f) as L6.
  unfold line40, zlength. cbv delta [DslBytes.byte] in *.
  generalize dependent (udecZ sz). generalize dependent (udecZ n). generalize dependent (sdecZ ov).
  generalize dependent (udecZ r). generalize dependent (sdecZ e). generalize dependent (sdecZ f). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma line40_bytes : forall sz n ov r e f, Forall (fun ch => 0 <= ch < 256) (line40 sz n ov r e f).
Proof.
  intros. unfold line40.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil
               | apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma arg_i40 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i R. cbn [Pf_iface.arg_static]. split; [exact R|].
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64). apply GzqArmLibP.mod64_mod32G.
Qed.
Lemma arg_lu40 : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof. intros u R. cbn [Pf_iface.arg_static]. split; [exact R|]. apply unsigned_lit. lia. Qed.

 
Lemma rc40_model : forall (ovb : bool) r e szv niv,
  rc40 (Z.b2z ovb) r e szv niv
  = (if (r =? 0) && (ovb || negb (szv =? 0) && negb (niv =? 0)) && negb (e =? Z_OK) && negb (e =? GzReadM.Z_BUF_ERROR)
     then DSL_LIBERR else DSL_OK).
Proof.
  intros ovb r e szv niv. unfold rc40, DSL_LIBERR, DSL_OK. unfold Z_OK, GzReadM.Z_BUF_ERROR.
  destruct ovb; cbn [Z.b2z]; destruct (r =? 0), (szv =? 0), (niv =? 0), (e =? 0), (e =? -5); reflexivity.
Qed.

 
Local Lemma stk_store4_40 : forall (m m' : word -> option byte) lo hi q w, stk psegsS m lo hi -> munch [(q, q + 4)] m m' ->
  wmono psegsS m m' -> rw_cells psegsS m' q [C4 w] -> 0 <= q -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi q w (L0 & H0 & HS) MU WM [[_ HB] _] Q0. split; [exact L0|]. split; [exact H0|].
  intros a Ha. destruct (HS a Ha) as [W [b B]]. split; [apply WM; exact W|].
  destruct HB as (B0 & B1 & HB). cbn [cells_bytes cbytes app] in HB, B1.
  destruct (Z_lt_ge_dec a q) as [L|L]; [| destruct (Z_lt_ge_dec a (q + 4)) as [L2|L2]].
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  - assert (I4 : (Z.to_nat (a - q) < length (le4 w ++ []))%nat) by (rewrite app_nil_r, length_le4; lia).
    pose proof (HB _ I4) as HBi.
    destruct (nth_error (le4 w ++ []) (Z.to_nat (a - q))) as [x|] eqn:NE; [| apply nth_error_None in NE; lia].
    exists x. replace (wa a) with (wa (q + Z.of_nat (Z.to_nat (a - q)))) by (f_equal; lia). exact HBi.
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
Qed.

 
Local Lemma presS_of_munch_out40 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.



Lemma mf_zexit_h40 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> 0 <= k -> d_pc d <= d_fe d -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k ZX A K P. unfold ZliftSExitP.zexit_shape in ZX. rewrite ZX. destruct d.
  constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.



Module Sz40.
  Import GzReadSzPf.
  Lemma gzfread_sz40 : forall garb f fuel sfuel ffuel size nitems g, SZ0 g -> 0 < GzStateS.gz_want g ->
    pk (fun r => szr g (snd r))
      (GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
         (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS garb) fuel sfuel ffuel size nitems g).
  Proof.
    intros garb f fuel sfuel ffuel size nitems g Z0 W. unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear.
    repeat stepRr. all: rcl.
  Qed.
End Sz40.



Lemma run40 : GzRdRunW.gzfread_runK_stmt.
Proof.
  apply GzRdRunWP.gzfread_runK_of.
  all: first [ exact GzReadRunPd.gz_fetch_runPdL | exact GzReadRunPd.gz_fetch_runPdS
             | exact GzReadDecompBPf.gz_decomp_user_runPdL_B | exact GzReadDecompBPf.gz_decomp_user_runPdS_B
             | (intros g0 W U B; exact (conj B (conj W U))) ].
Qed.

Section Arm40S.
  Context {rc : runConstT}.
   
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
   
  Hypothesis TW : F_printf_iface.towrite_stmt.
   
  Hypothesis Z40S : zstepS 40%N =
    @GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
      (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
      (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).
   
  Hypothesis HG0 : hget0_siteS.hget0_siteS_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis FLAG : flag_siteS.P_dsl_flag_S_stmt.
  Hypothesis GZE : GzqStmtPS.gzerror_stmtPS.
  Hypothesis GZF : GzqStmtPS.gzeof_stmtPS.
  Hypothesis REPORT : report_siteGPS.report_siteGPS_stmt.
  Variable GZFREAD_DEPTH_S : Z.
  Hypothesis GZFR_LE : 0 <= GZFREAD_DEPTH_S <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis GZFR : @GzRdOpsP.gzfread_stmtWRK rc DPSImg.psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel
                      (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
                      LibBlkMap.bmap gz_defrep gz_infrep AddrPS.f_gzfread GZFREAD_DEPTH_S RMalloc_iface.rclient_addr.
  

  Hypothesis GZEA : forall m L p g, GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ ->
    (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0).
  

  Hypothesis GZSZ0 : forall m L p g, GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ ->
    (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0).
   
  Hypothesis GZOK : forall m L p g, GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.
  Hypothesis GZWQ : forall m L p g, GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g.
  Hypothesis GZUI : forall m L p g, GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzUI g.
  Hypothesis GZWB : forall m L p g, GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzWB g.
  Hypothesis GZRH : forall m L p g, GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ -> GzReadM.gz_rhinv g.
  Hypothesis GZCP0 : forall m L p g, GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ -> (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0).
  Hypothesis GZRF : forall m L p g, GzReadP.rep psegsS gz_defrep gz_infrep m L p g -> GzReadM.gz_rhinv g ->
    GzReadRun.gz_rdW g -> (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0) ->
    (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0) -> GzEAKeepLoad.gz_ea g ->
    gz_rhinv m L p g.
   
  Hypothesis BK40 : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 40%N.
  Hypothesis BKK40 : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 40%N.

   
  Lemma S_ARM_ENTRY_40 : S_ARM_ENTRY 40%N = (addr! (AddrPS.f_dsl_step + 0xa04)).
  Proof. reflexivity. Qed.

   
  Lemma bnd40 : forall d : DS, A26D.boundedD 4096 d = ((Z.to_N (fst (A26D.u16D d)) mod 4097)%N, snd (A26D.u16D d)).
  Proof. intros d. unfold A26D.boundedD. destruct (A26D.u16D d) as [x d1]. reflexivity. Qed.

   
  Lemma flagstep40 : forall F (d : DS) st (m : mem) c (LA LBL : list block) (Q' : machine_state -> Prop) (FR : bvmap 5 word)
      (fc : bv 32) (SP : Z)
      (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    (forall (m1 : mem) (y1 y11 y12 y13 y14 : word),
       MemInvScNL hp F (snd (PA_model.flagD d)) st m1 (flag_vmc c (to_bytes (d_prog d))) LA LBL
         (Z_to_bv 64 (DslZlibS.zt_errno (d_t (snd (PA_model.flagD d))))) ->
       librep m1 (snd (PA_model.flagD d)) (pws c) LA LBL ->
       PA_model.dkeep d (snd (PA_model.flagD d)) ->
       munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F + S_V_OFF + 576, ac_sp F + S_V_OFF + 584)] m m1 ->
       wmono psegsS m m1 ->
       evt psegsS Q' (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9
                            (Z_to_bv 64 (Z.b2z (fst (PA_model.flagD d)))) y11 y12 y13 y14
                            x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        FR (ret_pc x1) fc None m1 (seg_rom psegsS))) ->
    evt psegsS Q' (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 (Z_to_bv 64 (ac_sp F + S_V_OFF))
                         x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     FR (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM FLAG.
    intros until x31. intros AOK NL LR K.
    pose proof NL as (V & REL & WF & CH & SCR & HP & C6B & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (S_A18_H.u8_pre_of18 hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & Frest).
    assert (PB : u8ro psegsS m (mv_prog c) (to_bytes (d_prog d))) by (rewrite F1; unfold u8ro; exact PAY).
    assert (FOK : flag_ok c).
    { pose proof (vw_bits _ WF) as WB. pose proof (vw_nbits _ WF) as WNB.
      pose proof REL as RX. unfold vm_rel in RX.
      repeat match type of RX with _ /\ _ => let A := fresh "RX" in destruct RX as [A RX] end.
      unfold flag_ok. lia. }
    destruct (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (EV & REL1 & WF1 & KP).
    pose proof KP as (KP1 & KP2 & KP3 & KP4 & KP5 & KP6 & KP7 & KP8 & KP9 & _).
    eapply evt_cut.
    { eapply (FLAG SP (ac_sp F + S_V_OFF) c (to_bytes (d_prog d)) m FR fc); [exact V| exact PB| exact MEMI| exact PRE| exact FOK]. }
    intros ms1 (y1 & y11 & y12 & y13 & y14 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
    rewrite <- EV.
    assert (WB1 : PA_fr_lib.wbelow [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F + S_V_OFF + 576, ac_sp F + S_V_OFF + 584)]
                    (ac_lo F) (ac_sp F + S_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *; lia. }
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1|]. cbn [disjoint_from].
      unfold S_V_OFF. repeat split; try exact I; lia. }
    apply (K m1 y1 y11 y12 y13 y14); [| | exact KP| exact MU1| exact WM1].
    - eapply (S_A18_H.minvnl_reframe18 hp F d (snd (PA_model.flagD d)) st m m1 _ c);
        first [ exact AOK| exact NL| exact MU1| exact WM1| exact WB1| exact MI1| exact ST1| exact V1| exact REL1| exact WF1
              | reflexivity | exact KP6| exact KP4| exact KP5| exact KP7| exact KP1| exact KP2| exact KP8| exact KP9
              | exact (flagD_steps40 d) ].
    - apply (LR_VM m1 d (snd (PA_model.flagD d)) (pws c) LA LBL); [| exact KP4| exact KP5| exact KP7| exact KP6].
      eapply (S_A18_proof.lr_stack18 librep LR_FRAME F st m m1 d (pws c) LA LBL _ (ac_sp F + S_V_OFF + 648));
        [exact AOK| exact LR| exact HP| | exact MU1| exact WB1].
      eapply PA_fr_lib.arena_chain_blocks_of. exact CH.
  Qed.

  

  Lemma a40_tail : forall (F : actxS) (d : DS) (m : mem) (sv : list word) (loc : list byte)
      (d5 : DS) (s5 : PState) (m5 : mem) (c5 : vmc) (LA5 LBL5 : list block)
      (pv : Z) (g1 : GzStateS.gzst) (r : Z) (bytes : list Z) (ovb : bool) (cz szv niv s1v KT : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> arm_room d -> length sv = 13%nat ->
    MemInvScNL hp F d5 s5 m5 c5 LA5 LBL5 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d5))) -> librep m5 d5 (pws c5) LA5 LBL5 ->
    GzStateP.gzrep psegsS gz_defrep gz_infrep m5 (LibBlkMap.bmap (d_blocks d5) LBL5) pv g1 ->
    0 < pv -> pv + 248 <= ATOP ->
    rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsS m5 (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
    presS F (winArmS F) m m5 -> mf KT d d5 -> 0 <= KT <= 9 -> d_pc d5 <= d_fe d5 -> d_out_bytes d5 = d_out_bytes d ->
    frm0 fc ->
    0 <= r < 2^64 -> (ovb = true -> r = 0) -> 0 <= cz < 17 -> szv = (if ovb then 4294967297 else cz) ->
    0 <= niv < 2^64 -> s1v = (if ovb then 0 else niv) ->
    (negb ovb && (0 <? r) = true ->
       0 <= r * szv <= 32768 /\ r * szv <= Z.of_nat (length bytes) /\ Forall (fun b => 0 <= b < 256) bytes
       /\ u8ro psegsS m5 S_SC_IO (F_fmt_fp_lib.zb (firstn (Z.to_nat (r * szv)) bytes))) ->
    implM psegsS (tail40 ovb szv niv r bytes g1 d5) s5 (arm_postS librep hp F 40 d m sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31d0))) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (wz (ac_gp F))
               (wz RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 s1v) (Z_to_bv 64 r)
               a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pv) (Z_to_bv 64 (Z.b2z ovb)) (Z_to_bv 64 (if ovb then 0 else cz))
               (Z_to_bv 64 szv) (Z_to_bv 64 niv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31d0))) fc None m5 (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM TW NOTE GZE GZF REPORT.
    intros F d m sv loc d5 s5 m5 c5 LA5 LBL5 pv g1 r bytes ovb cz szv niv s1v KT t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10
      s11 t3 t4 t5 t6 FR fc AOK AR LSV NL5 LR5 GR5 P0 PVA SV5 LOC5 PRA5 MF5 KTR PC5 OB5 FC5 RR OVR CR SZE NIR S1E FIN.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AR as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof NL5 as (V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & CB5 & AEF5 & SO5 & PAY5 & CFG5 & IB51 & IB52 & IB53 & ERR5
                       & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5).
    assert (MC5 : MemInvSc librep hp F d5 s5 m5 c5) by (apply MemInvSc_NL; exists LA5, LBL5; split; [exact NL5 | exact LR5]).
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
     
    assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv)).
    { destruct GR5 as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni0 & no0 & ao & pad1 & pad2 & zr1 & zr2 &
                       (k & Hk & HA & Hn) & _).
      pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
      clear - HA Hn R4 R5. lia. }
    assert (VALID1 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true).
    { destruct GR5 as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni0 & no0 & ao & pad1 & pad2 & zr1 & zr2 &
                       _ & _ & _ & _ & _ & _ & _ & _ & _ & GM & _).
      destruct GM as [E|E]; rewrite E; reflexivity. }
    pose proof (GzqRepCellsP.gzrep_bounds psegsS gz_defrep gz_infrep m5 _ pv g1 GR5) as (_ & _ & GRB).
    destruct (GzqLocalsP.gzrep_gzerror_cells psegsS gz_defrep gz_infrep m5 _ pv g1 GR5 P0) as (ma & GE).
    pose proof (GzqRepCellsP.gzrep_gzeof_cells psegsS gz_defrep gz_infrep m5 _ pv g1 GR5 P0) as GC.
    assert (ER1 : - 2 ^ 31 <= GzStateS.gz_err g1 < 2 ^ 31).
    { destruct GE as (_ & _ & _ & GE4 & _). unfold GzStateS.gz_s32 in GE4. clear - GE4. lia. }
    set (ef := GzRdArmsS.gz_eofS g1).
    assert (EFR : - 2 ^ 31 <= ef < 2 ^ 31).
    { unfold ef, GzRdArmsS.gz_eofS. destruct GC as (_ & _ & _ & G4 & _). unfold GzStateS.gz_s32 in G4.
      destruct (GzStateS.gz_mode g1 =? GzStateS.GZ_READ); clear - G4; lia. }
    assert (EV : GzqLeaf.gzeof_val pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) = ef).
    { unfold GzqLeaf.gzeof_val, ef, GzRdArmsS.gz_eofS. rewrite (proj2 (Z.eqb_neq pv 0)) by lia. reflexivity. }
    apply PA_fr_lib.implM_prefix'.
     
    eapply (seg40_err _ (ac_sp F - 336) loc m5 FR fc); [exact LOC5 | exact MEMI5 |].
    intros m6 L6 C6 MU6 WM6 MI6.
    assert (TRH6 : forall A cs, rw_cells psegsS m5 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m6 A cs).
    { intros A cs RC HA1. eapply (rw_cells_transport psegsS); [exact RC| exact MU6| exact WM6|].
      cbn [disjoint_from]. split; [clear - HA1 AL ALO ARS; lia| exact I]. }
    destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
    eapply (GZE _ pv (ac_sp F - 336 + 112) (GzStateS.gz_mode g1) (GzStateS.gz_err g1) ma m6 FR fc).
    { exact MI6. }
    { right. split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
      split; [apply TRH6; [exact GE6| cbn [cells_size csize]; clear - PVR; lia]|].
      split; [apply TRH6; [exact GE7| cbn [cells_size csize]; clear - PVR; lia]|].
      apply TRH6; [exact GE8| cbn [cells_size csize]; clear - PVR; lia]. }
    { right. split; [clear - PVR AL ALO ARS ATR AB47; lia|]. split; [clear - PVR AL ALO ARS ATR AB47; lia|].
      split; [exists (Z_to_bv 64 0); exact C6|]. right. clear - PVR AL ALO ARS ATR AB47. lia. }
    { intros y11'' y12'' y13'' NS. exfalso. unfold GzqLeaf.gzerror_stores in NS.
      rewrite VALID1, (proj2 (Z.eqb_neq pv 0)), (proj2 (Z.eqb_neq (ac_sp F - 336 + 112) 0)) in NS
        by (clear - P0 AL ALO ARS ATR AB47; lia).
      discriminate. }
    intros m7 y11'' y12'' y13'' STO CQ7 MU7 WM7 MI7.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31e4)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31e4)))
      by (apply bv_eq; vm_compute; reflexivity).
     
    eapply (seg40_eof _ (ac_sp F - 336) (GzStateS.gz_err g1) m7 FR fc); [exact CQ7 |].
    assert (MU57 : munch [(ac_sp F - 336 + 112, ac_sp F - 336 + 116)] m5 m7).
    { intros x Hx. rewrite (MU7 x).
      - apply MU6. exact Hx.
      - cbn [outside] in *. replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact Hx. }
    assert (WM57 : wmono psegsS m5 m7) by exact (wmono_trans psegsS m5 m6 m7 WM6 WM7).
    assert (TRH7 : forall A cs, rw_cells psegsS m5 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsS m7 A cs).
    { intros A cs RC HA1. eapply (rw_cells_transport psegsS); [exact RC| exact MU57| exact WM57|].
      cbn [disjoint_from]. split; [clear - HA1 AL ALO ARS; lia| exact I]. }
    assert (GC7 : GzqLeaf.gzeof_cells psegsS m7 pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1)).
    { destruct GC as (G1 & G2 & G3 & G4 & G5 & G6).
      split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|].
      split; [apply TRH7; [exact G5| cbn [cells_size csize]; clear - PVR; lia]|].
      apply TRH7; [exact G6| cbn [cells_size csize]; clear - PVR; lia]. }
    eapply (GZF _ pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) m7 FR fc); [exact MI7| right; exact GC7|].
    intros y11 y12. rewrite EV.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31f0)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31f0)))
      by (apply bv_eq; vm_compute; reflexivity).
     
    eapply seg40_note. apply evt_done.
    unfold tail40.
    set (szn := if ovb then 0 else szv). set (nin := if ovb then 0 else niv). set (ovz := if ovb then 1 else 0).
    change (DslBytes.s "gz_fread size=" ++ udecZ szn ++ DslBytes.s " n=" ++ udecZ nin ++ DslBytes.s " ov=" ++ sdecZ ovz
            ++ DslBytes.s " rc=" ++ udecZ r ++ DslBytes.s " err=" ++ sdecZ (GzRdArmsS.gz_errS g1) ++ DslBytes.s " eof="
            ++ sdecZ (GzRdArmsS.gz_eofS g1) ++ [10])
      with (line40 szn nin ovz r (GzStateS.gz_err g1) ef).
     
    assert (ST7 : stk psegsS m7 (ac_lo F) (ac_sp F)).
    { apply (stk_store4_40 m5 m7 (ac_lo F) (ac_sp F) (ac_sp F - 336 + 112) (Z_to_bv 64 (GzStateS.gz_err g1)) ST5);
        [| exact WM57| exact CQ7| clear - AL ALO ARS; lia].
      replace (ac_sp F - 336 + 112 + 4) with (ac_sp F - 336 + 116) by lia. exact MU57. }
    assert (V7 : VAT psegsS m7 (ac_sp F + S_V_OFF) c5).
    { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V5| exact MU57| exact WM57|].
      cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
    assert (MC7 : MemInvSc librep hp F d5 s5 m7 c5).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d5 d5 s5 m5 m7 _ c5 c5 AOK MC5 MU57 WM57); try reflexivity.
      - unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold S_V_OFF; clear - AL ALO ARS ATR AB47; lia.
      - exact MI7.
      - exact ST7.
      - exact V7.
      - exact REL5.
      - exact WF5. }
    assert (SZNR : 0 <= szn < 2^64) by (unfold szn; destruct ovb; clear - CR SZE; [lia| subst szv; lia]).
    assert (NINR : 0 <= nin < 2^64) by (unfold nin; destruct ovb; clear - NIR; lia).
    assert (OVR' : -2^31 <= ovz < 2^31) by (unfold ovz; destruct ovb; lia).
    assert (RRR : 0 <= r < 2^64) by exact RR.
    assert (E4 : Z_to_bv 64 (if ovb then 0 else cz) = Z_to_bv 64 szn) by (unfold szn; rewrite SZE; destruct ovb; reflexivity).
    assert (E1 : Z_to_bv 64 s1v = Z_to_bv 64 nin) by (unfold nin; rewrite S1E; reflexivity).
    assert (E3 : Z_to_bv 64 (Z.b2z ovb) = Z_to_bv 64 ovz) by (unfold ovz; destruct ovb; reflexivity).
    rewrite E4, E1, E3, (sx32_small _ ER1).
    assert (NDP : S_VNOTE_DEPTH <= 65536) by (apply Z.leb_le; vm_compute; reflexivity).
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d5 s5 m7 c5 FMT40 (line40 szn nin ovz r (GzStateS.gz_err g1) ef)
                [PA_lu szn; PA_lu nin; PA_i ovz; PA_lu r; PA_i (GzStateS.gz_err g1); PA_i ef] AddrPS.a_dsl_step_81 [] []).
      - exact AOK.
      - exact MC7.
      - apply GzqArmLibP.rw_cells_nilG; clear - AL ALO ARS ATR AB47; lia.
      - cbn [cells_size Z.of_nat]; unfold S_DS_FRAME; lia.
      - exact SPD16.
      - unfold S_DS_FRAME; lia.
      - clear - NDP ARS AL ALO; lia.
      - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply GzqArmLibP.rw_cells_nilG;
          clear - AL ALO ARS ATR AB47; lia.
      - vm_compute; reflexivity.
      - cbn [note_siteGS.args_static_S Pf_iface.args_static Pf_iface.arg_static app].
        split; [exact (arg_lu40 _ SZNR)|]. split; [exact (arg_lu40 _ NINR)|]. split; [exact (arg_i40 _ OVR')|].
        split; [exact (arg_lu40 _ RRR)|]. split; [exact (arg_i40 _ ER1)|]. split; [exact (arg_i40 _ EFR)| exact I].
      - apply line_renders40; assumption.
      - vm_compute; reflexivity.
      - apply line40_len.
      - apply line40_bytes.
      - change (zlength (@nil word)) with 0. unfold S_V_OFF. lia.
      - rewrite OB5. clear - RM3. lia.
      - exact FC5. }
    cbv beta. intros [] d8 s8' ms8 PO8.
    destruct PO8 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FRM8
                     & Ed8 & MC8 & FC8 & PR8 & MU8 & WM8).
    cbn [snd] in Ed8, MC8. subst d8.
    set (L8 := line40 szn nin ovz r (GzStateS.gz_err g1) ef) in *.
    pose proof (line40_len szn nin ovz r (GzStateS.gz_err g1) ef) as LL8. fold L8 in LL8.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x3218)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x3218)))
      by (apply bv_eq; vm_compute; reflexivity).
     
    assert (SV7 : rw_cells psegsS m7 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV5| exact MU57| exact WM57|].
      cbn [disjoint_from]. unfold S_DS_SAVES_OFF. split; [lia| exact I]. }
    assert (LOC7 : exists loc', rw_cells psegsS m7 (ac_sp F - 336) [CB 232 loc']).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsS m6 _ _ 0 1 L6) as P1. cbn in P1. rewrite Z.add_0_r in P1.
      pose proof (GzqRepCellsP.rw_cells_slice psegsS m6 _ _ 2 1 L6) as P3. cbn in P3.
      assert (P1' : rw_cells psegsS m7 (ac_sp F - 336) [CB 112 (firstn 112 loc)]).
      { eapply (rw_cells_transport psegsS); [exact P1| exact MU7| exact WM7|]. cbn [disjoint_from]. split; [cbn; lia| exact I]. }
      assert (P3' : rw_cells psegsS m7 (ac_sp F - 336 + 116) [CB 116 (skipn 116 loc)]).
      { eapply (rw_cells_transport psegsS); [exact P3| exact MU7| exact WM7|]. cbn [disjoint_from]. split; [lia| exact I]. }
      assert (J : rw_cells psegsS m7 (ac_sp F - 336)
                    [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 (skipn 116 loc)]).
      { apply (GzqLocalsP.rw_cells_app2 psegsS m7 _ [CB 112 (firstn 112 loc)]
                 [C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 (skipn 116 loc)]); [exact P1'|].
        replace (ac_sp F - 336 + Z.of_nat (cells_size [CB 112 (firstn 112 loc)])) with (ac_sp F - 336 + 112) by reflexivity.
        apply (GzqLocalsP.rw_cells_app2 psegsS m7 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g1))] [CB 116 (skipn 116 loc)]);
          [exact CQ7|].
        replace (ac_sp F - 336 + 112 + Z.of_nat (cells_size [C4 (Z_to_bv 64 (GzStateS.gz_err g1))])) with (ac_sp F - 336 + 116)
          by (cbn; lia).
        exact P3'. }
      exact (GzqLocalsP.locals_merge112 psegsS m7 _ _ _ _ J). }
    destruct LOC7 as (loc7 & LOC7).
    assert (SV8 : rw_cells psegsS m8 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (GzqArmLibP.rw_cells_presSG F (winVS F)); [exact SV7| exact PR8| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
      intros q Hq X. rewrite GzqArmLibP.cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *.
      clear - Hq X; lia. }
    assert (LOC8 : rw_cells psegsS m8 (ac_sp F - 336) [CB 232 loc7]).
    { eapply (GzqArmLibP.rw_cells_presSG F (winVS F)); [exact LOC7| exact PR8| unfold S_DS_FRAME; lia|].
      intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. clear - Hq X; lia. }
     
    assert (PR57 : presS F (winArmS F) m5 m7).
    { apply (presS_of_munch_out40 F _ _ m5 m7 MU57 WM57). intros a Ha HC.
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDS, S_DS_SAVES_OFF, S_DS_FRAME. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        cbn [outside]. split; [clear - R1 R4 R5 Hr AL ALO ARS; lia| exact I].
      - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1. split; [clear - H1 AL ALO ARS ATR AB47; lia| exact I]. }
    assert (PRA8 : presS F (winArmS F) m m8).
    { eapply PA_fr_lib.presS_trans; [exact PRA5|]. eapply PA_fr_lib.presS_trans; [exact PR57|].
      eapply GzqArmLibP.presS_monoG; [exact PR8| intros q X; left; exact X]. }
    assert (MF8 : mf (KT + 1) d (PA_model.vnote_d true L8 d5)).
    { eapply mf_trans; [exact MF5| apply PA_model.vnote_d_mf; [lia| exact PC5]| lia| lia]. }
    assert (R0 : 0 <= r) by lia.
    assert (OVZR : 0 <= ovz < 2^64) by (unfold ovz; destruct ovb; lia).
    assert (SZVR : 0 <= szv < 2^64) by (rewrite SZE; destruct ovb; lia).
    destruct (negb ovb && (0 <? r)) eqn:REPB.
    -  
      pose proof (FIN eq_refl) as (RS0 & RSL & FB & U8).
      apply andb_prop in REPB. destruct REPB as [NOV RP]. apply negb_true_iff in NOV. apply Z.ltb_lt in RP.
      assert (OVZ0 : ovz = 0) by (unfold ovz; rewrite NOV; reflexivity).
      assert (SZE' : szv = cz) by (rewrite SZE, NOV; reflexivity).
      set (k := Z.to_nat (r * szv)).
      set (p := firstn k bytes).
      assert (ZLP : zlength p = r * szv).
      { unfold p, k, zlength. rewrite length_firstn. rewrite Nat2Z.inj_min, Z2Nat.id by lia. lia. }
      assert (FBP : Forall (fun b => 0 <= b < 256) p).
      { unfold p. rewrite <- (firstn_skipn k bytes) in FB. apply Forall_app in FB. exact (proj1 FB). }
      assert (U8P : u8ro psegsS m8 S_SC_IO (F_fmt_fp_lib.zb p)).
      { unfold u8ro in *. eapply (bytes_at_transport psegsS); [| exact MU8|].
        - eapply (bytes_at_transport psegsS); [exact U8| exact MU57|].
          unfold F_fmt_fp_lib.zb. rewrite length_map. cbn [disjoint_from]. unfold S_SC_IO.
          split; [| exact I]. clear - RS0 AL ALO ARS ZLP. unfold zlength in ZLP. unfold ATOP_MIN in AL. lia.
        - unfold F_fmt_fp_lib.zb, note_siteGS.noteW_GS. rewrite length_map. cbn [disjoint_from].
          unfold S_SC_IO. clear - RS0 AL ALO ARS ZLP. unfold zlength in ZLP. unfold ATOP_MIN in AL. unfold S_V_OFF.
          repeat split; try exact I; lia. }
      apply PA_fr_lib.implM_prefix'.
      eapply (seg40_rep _ ovz r szv m8 FR8 fc8); [exact OVZR| exact RR| exact SZVR| |].
      { intros [H|H]; exfalso; lia. }
      intros _ _.
      replace (Z_to_bv 64 (r * szv)) with (Z_to_bv 64 (zlength p)) by (rewrite ZLP; reflexivity).
      replace (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x323c))) with (Z_to_bv 64 S_TAIL_REPORT.S_TAIL_E2)
        by (apply bv_eq; vm_compute; reflexivity).
      apply evt_done.
      eapply implMD_bind.
      { eapply (S_TAIL_REPORT_proof.S_TAIL_REPORT_E2_proof librep hp LR_FRAME LR_VM TW REPORT F
                  (PA_model.vnote_d true L8 d5) s8' m8 _ AddrPS.a_dsl_step_34 0 AddrPS.d_sc_io (DslBytes.s "  data") p).
        - exact AOK.
        - exact MC8.
        - exact SPD16.
        - clear - NDP ARS AL ALO; unfold S_DS_FRAME; lia.
        - vm_compute; reflexivity.
        - cbn; lia.
        - lia.
        - exact FBP.
        - exact U8P.
        - unfold S_SC_IO in *; lia.
        - rewrite ZLP. unfold S_SC_IO in *; clear - RS0. lia.
        - pose proof (mf_out_bytes _ _ _ MF8) as OBB. clear - OBB RM3 KTR. nia.
        - exact FRM8. }
      cbv beta. intros [] d9 s9' ms9 PO9.
      destruct PO9 as (w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & FR9 & fc9 & m9 & -> & FRM9
                       & Ed9 & MC9 & PR9 & MU9 & WM9).
      cbn [snd] in Ed9, MC9. subst d9.
      apply implMD_ret. apply evt_done.
      assert (SV9 : rw_cells psegsS m9 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (GzqArmLibP.rw_cells_presSG F (winVS F)); [exact SV8| exact PR9| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
        intros q Hq X. rewrite GzqArmLibP.cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *.
        clear - Hq X; lia. }
      assert (LOC9 : rw_cells psegsS m9 (ac_sp F - 336) [CB 232 loc7]).
      { eapply (GzqArmLibP.rw_cells_presSG F (winVS F)); [exact LOC8| exact PR9| unfold S_DS_FRAME; lia|].
        intros q Hq X. cbn in Hq. unfold winVS, S_V_OFF in *. clear - Hq X; lia. }
      assert (PRA9 : presS F (winArmS F) m m9).
      { eapply PA_fr_lib.presS_trans; [exact PRA8|]. eapply GzqArmLibP.presS_monoG; [exact PR9| intros q X; left; exact X]. }
      assert (MF9 : mf (KT + 1 + 1) d (PA_model.vnote_d true (firstn 239 (DslState.report_line (DslBytes.s "  data") 0 p))
                                          (PA_model.vnote_d true L8 d5))).
      { eapply mf_trans; [exact MF8| apply PA_model.vnote_d_mf| lia| lia].
        - unfold zlength. rewrite length_firstn. lia.
        - exact (PA_model.mf_pcfe _ _ _ MF8). }
      unfold arm_postS.
      rewrite (proj2 (Z.eqb_neq r 0)) by lia. cbn [andb].
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM9|]. split; [unfold DSL_OK; lia|].
      split; [eexists; exact MC9|].
      split; [exact SV9|]. split; [exact LOC9|]. split; [exact PRA9|].
      eapply mf_arm_frame; [exact MF9| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      rewrite bindD_retD. apply implMD_ret.
      eapply (seg40_rep _ ovz r szv m8 FR8 fc8); [exact OVZR| exact RR| exact SZVR| |].
      2: { intros F0 RN. exfalso. unfold ovz in F0. destruct ovb; [discriminate F0|].
           cbn [negb andb] in REPB. apply Z.ltb_ge in REPB. lia. }
      intros _.
      eapply (seg40_rc _ ovz r (GzStateS.gz_err g1) szv niv m8 FR8 fc8); [exact OVZR| exact RR| exact ER1| exact SZVR| exact NIR|].
      intros z23. apply evt_done.
      unfold arm_postS.
      replace (rc40 ovz r (GzStateS.gz_err g1) szv niv)
        with (if (r =? 0) && (ovb || negb (szv =? 0) && negb (niv =? 0)) && negb (GzStateS.gz_err g1 =? Z_OK)
                 && negb (GzStateS.gz_err g1 =? GzReadM.Z_BUF_ERROR) then DSL_LIBERR else DSL_OK)
        by (unfold ovz; exact (eq_sym (rc40_model ovb r (GzStateS.gz_err g1) szv niv))).
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM8|].
      split; [match goal with |- context [if ?b then _ else _] => destruct b end; unfold DSL_LIBERR, DSL_OK; lia|].
      split; [eexists; exact MC8|].
      split; [exact SV8|]. split; [exact LOC8|]. split; [exact PRA8|].
      eapply mf_arm_frame; [exact MF8| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

  Lemma a40_rd40 :
      forall (F : actxS),
      forall (d : DS),
      forall (s : PState),
      forall (t0 : word),
      forall (t1 : word),
      forall (t2 : word),
      forall (a7 : word),
      forall (s7 : word),
      forall (s8 : word),
      forall (s9 : word),
      forall (s10 : word),
      forall (s11 : word),
      forall (t3 : word),
      forall (t4 : word),
      forall (t5 : word),
      forall (t6 : word),
      forall (sv : list word),
      forall (loc : list byte),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (m : mem),
      forall (AOK : sactx_ok F),
      forall (c : vmc),
      forall (DI : dinv d),
      forall (AR : arm_room d),
      forall (LSV : length sv = 13%nat),
      forall (FC : frm0 fc),
      forall (FS : (28 <= 40)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX ∧ SysAbsentOk.sys_absent_ok (zt_sys (d_t d))),
      forall (GRS : gz_roomS d),
      forall (XK : ExitKitP.exit_kitP m),
      forall (slot : N),
      forall (e : handle zobj),
      forall (d1 : DS),
      forall (y15 : word),
      forall (y16 : word),
      forall (m1 : mem),
      let c1 : vmc := set_pc c (hget0_siteS.hget0_pcS d) in
      let pv : Z := nthN slot (pws c) 0 in
      forall (SL : (slot < 16)%N),
      forall (EE : e = nthN slot (d_h d) h_empty),
      forall (HK : h_kind e = K_GZ),
      forall (P0 : 0 < pv),
      forall (MU1 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m m1),
      forall (WM1 : wmono psegsS m m1),
      let b0 : Z := if d_fe d1 <=? d_pc d1 then 0 else znth (d_prog d1) (d_pc d1) in
      forall (A16 : ac_sp F mod 16 = 0),
      forall (ALO : ATOP <= ac_lo F),
      forall (ARS : ac_lo F + ARM_STACK_S <= ac_sp F - S_DS_FRAME),
      forall (ATR : ac_sp F + S_TR_FRAME <= ac_ab F),
      forall (AB47 : ac_ab F <= 2 ^ 47),
      let P : list byte := to_bytes (d_prog d1) in
      forall (m2 : mem),
      forall (MU2 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m1 m2),
      forall (WM2 : wmono psegsS m1 m2),
      let c2 : vmc := set_pc c1 (u8_pc c1) in
      let d2 : DS := sd_pc d1 (u8_pc c1) in
      forall (LA2 : list block),
      forall (LBL2 : list block),
      forall (NL2 : MemInvScNL hp F d2 s m2 c2 LA2 LBL2 (Z_to_bv 64 (zt_errno (d_t d2)))),
      forall (m3 : mem),
      let u : Z := (A26D.u16D d2).1 in
      let d3 : DS := (A26D.u16D d2).2 in
      forall (KP3 : PA_model.dkeep d2 d3),
      forall (PS3 : PA_model.prstep d2 d3),
      forall (MU3 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m2 m3),
      forall (WM3 : wmono psegsS m2 m3),
      forall (m4 : mem),
      forall (y14' : word),
      let d4 : DS := (PA_model.flagD d3).2 in
      let c4 : vmc := flag_vmc (set_pc c2 (P_u16_u64.u16_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2)).2) (to_bytes (d_prog d3)) in
      forall (KP4 : PA_model.dkeep d3 d4),
      forall (MU4 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F + S_V_OFF + 576, ac_sp F + S_V_OFF + 584)] m3 m4),
      forall (WM4 : wmono psegsS m3 m4),
      forall (SV4 : rw_cells psegsS m4 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)),
      forall (LOC4 : rw_cells psegsS m4 (ac_sp F - S_DS_FRAME) [CB 232 loc]),
      forall (PRA4 : presS F (winArmS F) m m4),
      forall (ED2 : d2 = sd_pc d (u8_pc c1)),
      forall (PC2 : d_pc d2 <= d_fe d2),
      forall (MF4 : mf 0 d d4),
      forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
      forall (LA4 : list block),
      forall (LBL4 : list block),
      forall (NL4' : MemInvScNL hp F d4 s m4 c4 LA4 LBL4 (Z_to_bv 64 (zt_errno (d_t d4)))),
      forall (LR4' : librep m4 d4 (pws c4) LA4 LBL4),
      forall (WF4 : vm_wf d4),
      forall (HP4 : RHEAP s (ac_lb F ++ LA4 ++ LBL4) m4),
      forall (SYS4 : TrampSysStmtS.sys_cells m4 (zt_sys (d_t d4))),
      forall (SB4 : sbufs_cellsS m4),
      forall (WHL4 : length (d_h d4) = 16%nat),
      forall (DH4 : d_h d4 = d_h d),
      forall (EN : nthN slot (d_h d4) h_empty = e),
      forall (EIN : In e (d_h d4)),
      forall (g : GzStateS.gzst),
      forall (HPG : h_p e = Some (ZO_gz g)),
      forall (GHI : GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g),
      let cz : Z := u8_val c1 P mod 17 in
      forall (CR : 0 <= cz < 17),
      forall (ovb : bool),
      let szv : Z := if ovb then 4294967297 else cz in
      let niv : Z := if ovb then 4294967296 else clamp40 u cz in
      forall (NIR : 0 <= niv < 2 ^ 64),
      forall (GR : GzStateP.gzrep psegsS gz_defrep gz_infrep m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g),
      forall (GRG : GzStateS.gz_ranges g),
      forall (k0 : block),
      forall (HA0 : blk_addr k0 = pv),
      forall (Hn0 : 248 <= blk_size k0),
      forall (K0L : In k0 LBL4),
      forall (KR5 : blk_addr k0 + blk_size k0 <= 65536 ∨ (addr! (AddrPS.img_hi + 0x0)) <= blk_addr k0),
      forall (PVA : pv + 248 <= ATOP),
      forall (PC4 : d_pc d4 <= d_fe d4),
      forall (OB4 : d_out_bytes d4 = d_out_bytes d),
      forall (RD : GzStateS.gz_mode g = GzStateS.GZ_READ),
      implM psegsS (bindD (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, GzReadFuel.rd_look StrError.strerror_m) (λ G : Type, GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL szv niv g)) (λ '(r, bytes, g'), bindD (ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e)) (λ _ : (), bindD (znote ps_so set_so_ps (DslBytes.s "gz_fread size=" ++ udecZ (if ovb then 0 else szv) ++ DslBytes.s " n=" ++ udecZ (if ovb then 0 else niv) ++ DslBytes.s " ov=" ++ sdecZ (if ovb then 1 else 0) ++ DslBytes.s " rc=" ++ udecZ r ++ DslBytes.s " err=" ++ sdecZ (GzRdArmsS.gz_errS g') ++ DslBytes.s " eof=" ++ sdecZ (GzRdArmsS.gz_eofS g') ++ [10])) (λ _ : (), bindD (if negb ovb && (0 <? r) then zreport ps_so set_so_ps (DslBytes.s "  data") 0 (firstn (Z.to_nat (r * szv)) bytes) else ret ()) (λ _ : (), ret (if (r =? 0) && (ovb || negb (szv =? 0) && negb (niv =? 0)) && negb (GzRdArmsS.gz_errS g' =? Z_OK) && negb (GzRdArmsS.gz_errS g' =? Z_BUF_ERROR) then DSL_LIBERR else DSL_OK))))) d4) s (arm_postS librep hp F 40 d m sv (wz (ac_gp F)) (wz RATP)) (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31d0))) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 (if ovb then 0 else clamp40 u cz)) (Z_to_bv 64 (addr! (AddrPS.d_sc_io + 0x0))) (Z_to_bv 64 szv) (Z_to_bv 64 niv) (Z_to_bv 64 pv) y14' y15 y16 a7 (Z_to_bv 64 pv) (Z_to_bv 64 (Z.b2z ovb)) (Z_to_bv 64 (if ovb then 0 else cz)) (Z_to_bv 64 szv) (Z_to_bv 64 niv) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 (addr! (AddrPS.f_gzfread + 0x0))) fc None m4 (seg_rom psegsS)).
  Proof.
    intros F d s t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c DI AR LSV FC FS GRS XK slot e d1 y15 y16 m1 c1 pv SL EE HK P0 MU1 WM1 b0 A16 ALO ARS ATR AB47 P m2 MU2 WM2 c2 d2 LA2 LBL2 NL2 m3 u d3 KP3 PS3 MU3 WM3 m4 y14' d4 c4 KP4 MU4 WM4 SV4 LOC4 PRA4 ED2 PC2 MF4 RM2 LA4 LBL4 NL4' LR4' WF4 HP4 SYS4 SB4 WHL4 DH4 EN EIN g HPG GHI cz CR ovb szv niv NIR GR GRG k0 HA0 Hn0 K0L KR5 PVA PC4 OB4 RD. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (HPG4 : h_p (nthN slot (d_h d4) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
    pose proof (LR_BLKS m4 _ (pws c4) LA4 LBL4 LR4') as (PBK4 & LBR4).
    pose proof NL2 as (_ & _ & WF2 & _).
    assert (DI2 : dinv d2) by (rewrite ED2; apply S_A38_proof.dinv_sd_pc38; [exact DI | rewrite <- ED2; exact WF2]).
    pose proof (PA_model.prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    assert (DI4 : dinv d4) by exact (PA_model.flagD_dinv d3 DI3).
    pose proof (di_ids _ DI4) as [LT4 ND4].
    assert (NB4 : List.NoDup (map blk_id LBL4)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as NDA. rewrite !map_app in NDA.
      exact (NoDup_app_remove_l _ _ (NoDup_app_remove_l _ _ NDA)). }
    pose proof (GzInHeapS.gz_in_heap_slotS d4 (ac_lb F ++ LA4) LBL4 slot g HPG4 ND4 PBK4 LBR4 NB4) as GIH.
    assert (GND : List.NoDup (GzStateS.gz_blks g))
      by (destruct GIH as [X _]; exact (proj1 (stdpp.base.NoDup_ListNoDup _) X)).
    assert (DT4 : d_t d4 = d_t d).
    { transitivity (d_t d3); [destruct KP4 as (_ & _ & _ & _ & H & _); first [exact H | symmetry; exact H] |].
      transitivity (d_t d2); [destruct KP3 as (_ & _ & _ & _ & H & _); first [exact H | symmetry; exact H] |].
      rewrite ED2. destruct d; reflexivity. }
    assert (AN4 : d_alloc_n d4 = d_alloc_n d).
    { transitivity (d_alloc_n d3);
        [destruct KP4 as (_ & _ & _ & _ & _ & _ & _ & _ & H & _); first [exact H | symmetry; exact H] |].
      transitivity (d_alloc_n d2);
        [destruct KP3 as (_ & _ & _ & _ & _ & _ & _ & _ & H & _); first [exact H | symmetry; exact H] |].
      rewrite ED2. destruct d; reflexivity. }
    assert (SW4 : SysState.sys_wf (zt_sys (d_t d4))) by exact (SysCellsP.sys_cells_wf _ _ _ _ SYS4).
    pose proof (FS ltac:(lia)) as (FS40 & ABS40).
    

    assert (F2 : SysState.desc_of (zt_sys (d_t d4)) (GzStateS.gz_fd g) <> None ->
                 SysState.s_size (zt_sys (d_t d4)) <= GzReadM.GZ_RD_FILE_MAX).
    { intros DO. exact (GzArmRdF2.rd_f2_of_guard (zt_sys (d_t d4)) (GzStateS.gz_fd g)
                          ltac:(rewrite DT4; exact FS40) ltac:(rewrite DT4; exact ABS40) DO). }
     
    assert (ZTE4 : - 2^31 <= DslZlibS.zt_errno (d_t d4) < 2^31).
    { pose proof (LR_ZTINV _ _ _ _ _ LR4') as ZI4.
      destruct ZI4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact E. }
     
    assert (IMGLO : forall a, ExitKitP.exit_kit_cellsP a -> a < ac_lo F).
    { intros a Ha. pose proof (ExitKitP.exit_kit_cells_imgP a Ha) as (I1 & _).
      pose proof (@ATOP_range rc) as ARG. unfold ATOP_MIN, ATOP_MAX in ARG. clear - I1 ARG ALO. lia. }
    assert (LOV : ac_lo F <= ac_sp F + S_V_OFF)
      by (clear - ALO ARS ATR; unfold ARM_STACK_S, S_DS_FRAME, S_TR_FRAME, S_V_OFF in *; lia).
    assert (LOC4X : GzLocaleP.LOCALE_OK psegsS m4 (Z_to_bv 64 RATP)).
    { assert (XK1 : ExitKitP.exit_kitP m1).
      { eapply ExitKitP.exit_kitP_munch; [exact MU1 | exact WM1 | | exact XK].
        intros a Ha. pose proof (IMGLO a Ha) as Hl. cbn [outside]. repeat split; try exact I; clear - Hl LOV; lia. }
      assert (XK2 : ExitKitP.exit_kitP m2).
      { eapply ExitKitP.exit_kitP_munch; [exact MU2 | exact WM2 | | exact XK1].
        intros a Ha. pose proof (IMGLO a Ha) as Hl. cbn [outside]. repeat split; try exact I; clear - Hl LOV; lia. }
      assert (XK3 : ExitKitP.exit_kitP m3).
      { eapply ExitKitP.exit_kitP_munch; [exact MU3 | exact WM3 | | exact XK2].
        intros a Ha. pose proof (IMGLO a Ha) as Hl. cbn [outside]. repeat split; try exact I; clear - Hl LOV; lia. }
      assert (XK4 : ExitKitP.exit_kitP m4).
      { eapply ExitKitP.exit_kitP_munch; [exact MU4 | exact WM4 | | exact XK3].
        intros a Ha. pose proof (IMGLO a Ha) as Hl. cbn [outside]. repeat split; try exact I; clear - Hl LOV; lia. }
      exact (proj2 (proj2 XK4)). }
    assert (RAE : bv_unsigned (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31d0))) mod 2 = 0) by (vm_compute; reflexivity).
    pose proof GzArmCallP.gz_room_close as GRC.
    pose proof (vw_alloc_n _ WF4) as WA4.
     
    assert (ENT : GzRdDinvS.rd_entry g).
    { split; [exact (GZOK _ _ _ _ GHI GND)|]. intros MR.
      exact (conj (GZWQ _ _ _ _ GHI MR) (conj (GZUI _ _ _ _ GHI MR) (GZWB _ _ _ _ GHI MR))). }
    pose proof (GZRH _ _ _ _ GHI RD) as RH.
    assert (RDW : GzReadRun.gz_rdW g)
      by exact (conj (GZWB _ _ _ _ GHI RD) (conj (GZWQ _ _ _ _ GHI RD) (GZUI _ _ _ _ GHI RD))).
    pose proof (GZCP0 _ _ _ _ GHI RD) as CP0.
    pose proof (GZSZ0 _ _ _ _ GHI RD) as SZ0L.
    assert (MSGOK : GzReadRun.gz_msgok g).
    { intros EM. destruct GR as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni0 & no0 & ao & pad1 & pad2
                                 & zr1 & zr2 & _ & _ & _ & _ & _ & _ & _ & (_ & _ & MOK & _) & _).
      unfold GzStateP.msg_ok in MOK. destruct (GzStateS.gz_msg g) as [|b0' s0']; [reflexivity|].
      destruct MOK as (NE & _). contradiction (NE EM). }
     
    assert (AF4 : arm_frame d d4) by (eapply mf_arm_frame; [exact MF4 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    assert (DS4 : d_steps d4 = d_steps d) by (destruct AF4; assumption).
    pose proof GRS as (GS1 & GSR).
    assert (RU0 : GzBoundS.gz_runU (d_steps d - 1) g) by (apply (GSR slot g SL); rewrite <- EE; exact HPG).
    assert (BND : GzBoundS.gz_bndU g).
    { apply (GzBoundS_proof.gz_runU_bnd (d_steps d - 1) g); [| exact RU0].
      pose proof (vw_steps _ WF4) as W1. pose proof (vw_budget _ WF4) as W2. pose proof (vw_step_max _ WF4) as W3.
      rewrite DS4 in W1. unfold GzBoundS.GZ_STEPS_MAX. clear - GS1 W1 W2 W3. lia. }
    assert (RB : GzReadFuel.rd_bounded g (ZHooksS.gs0 d4)).
    { pose proof (GzReadM.gz_rhinv_want g RH) as (W1 & W2).
      split; [exact RH|]. split; [unfold GzReadM.GZ_RD_BUF_MAX; lia|]. split; [unfold GzReadM.GZ_RD_BUF_MAX; lia|].
      cbn [ZHooksS.gs_sys ZHooksS.gs0]. rewrite DT4. unfold GzReadM.GZ_RD_FILE_MAX. unfold SysState.FILE_MAX in FS40.
      lia. }
     
    assert (SZ0 : 0 <= szv) by (unfold szv; destruct ovb; clear - CR; lia).
    assert (NI0 : 0 <= niv) by (clear - NIR; lia).
    assert (CLB : ovb = false -> 0 <= szv * niv <= 32768).
    { intros OF. unfold szv, niv. rewrite OF. cbv iota. unfold clamp40. cbv zeta.
      pose proof (Z.mod_pos_bound u 4097 ltac:(clear; lia)) as NB'.
      destruct (Z.eqb_spec cz 0) as [Z0|Z0]; [rewrite Z0; clear; lia|].
      destruct (Z.ltb_spec (u mod 4097 * cz) 32769) as [L|L]; [clear - L NB' CR; nia|].
      assert (CP : 0 < cz) by (clear - CR Z0; lia).
      pose proof (Z.mul_div_le 32768 cz CP) as MD. pose proof (Z.div_pos 32768 cz ltac:(clear; lia) CP) as DP.
      clear - MD DP CP. nia. }
    assert (LENB : szv * niv <= GzReadM.GZ_RD_LEN_MAX \/ 2 ^ 64 <= szv * niv).
    { destruct ovb eqn:OB.
      - right. unfold szv, niv. cbv iota. clear. lia.
      - left. pose proof (CLB eq_refl) as C. unfold GzReadM.GZ_RD_LEN_MAX. clear - C. lia. }
    assert (FLR : 0 <= GzRdOpsP.fread_len szv niv <= 32768).
    { unfold GzRdOpsP.fread_len.
      destruct ((szv =? 0) || (szv * niv <? 2 ^ 64)) eqn:E; [| clear; lia].
      destruct ovb eqn:OB.
      - exfalso. unfold szv, niv in E. cbv iota in E. discriminate E.
      - exact (CLB eq_refl). }
    assert (FLZ : ovb = true -> GzRdOpsP.fread_len szv niv = 0).
    { intros OT. unfold GzRdOpsP.fread_len, szv, niv. rewrite OT. reflexivity. }
     
    destruct (run40 g szv niv ENT SZ0 NI0) as [j RUNL].
    destruct (RUNL (ZHooksS.gs0 d4) SW4)
      as (ga1 & gs1 & es1 & RR1 & RLG & RSC & RCF & REV & TK1 & NT1 & RRQ & RPK & RSW & RREL).
     
    pose proof (GZFR pv g S_SC_IO szv niv GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) (Nat.le_refl _) (Nat.le_refl _) LENB)
      as CT.
    unfold GzRdOpsP.rdo_contractKB, GzRdOpsP.rdo_contractBX in CT.
    assert (RMT : d_alloc_n d4 + GzRdOpsP.GZFREAD_TICKS_W < 2^31).
    { unfold GzRdOpsP.GZFREAD_TICKS_W. rewrite AN4.
      clear - RM2. lia. }
    pose proof (@GzArmCallP.minv_gz_call_pre_room rc librep hp F d4 s m4 c4 LA4 LBL4 (ac_sp F - S_DS_FRAME)
                  GZFREAD_DEPTH_S GzRdOpsP.GZFREAD_TICKS_W (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31d0))) fc
                  AOK NL4' LR4' LR_BLKS DI4 RMT) as PRE0.
    eapply implMD_bind.
    { eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free psegsS _ ZHooksD.G0 _ snd
                (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept) GzRdDinvS.GZFREAD_RUN_TICKS j d4 slot g s).
      - exact RUNL.
      - intros a kept PK. exact PK.
      - exact SW4.
      - exact HPG4.
      - exact PBK4.
      - exact ND4.
      - exact LT4.
      - clear - WA4. lia.
      - unfold GzRdDinvS.GZFREAD_RUN_TICKS. clear - WA4. lia.
      - eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d4 ga1 gs1 s); [exact RR1|].
        match goal with |- implM _ (ZHooksS.zliftS _ _ _ ?M _) _ _ _ =>
          rewrite (zliftS_ext40 ZHooksD.G0 M (fun hk => GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h)
                     (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL)
                     hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL szv niv g) d4)
        end.
        2: reflexivity.
        assert (TKW : 0 <= GzRdOpsP.GZFREAD_TICKS_W <= ARM_TICKS_MAX)
          by (unfold GzRdOpsP.GZFREAD_TICKS_W, ARM_TICKS_MAX; lia).
        assert (DLO : ac_lo F + GZFREAD_DEPTH_S <= ac_sp F - S_DS_FRAME)
          by (clear - GZFR_LE GRC ARS; unfold ARM_STACK_S, S_DS_FRAME, S_TR_FRAME in *; lia).
        assert (DHI : ac_sp F - S_DS_FRAME <= GzArmCallP.gzarm_sp F) by (unfold GzArmCallP.gzarm_sp; lia).
        assert (SPD16 : (ac_sp F - S_DS_FRAME) mod 16 = 0)
          by (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
        assert (SPR0 : 0 <= ac_sp F - S_DS_FRAME < 2^64)
          by (clear - ALO ARS ATR AB47 AL; unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME, ATOP_MIN in *; lia).
        eapply (CT d4 s (ac_lb F ++ LA4) LBL4 m4).
        *  
          split; [unfold S_SC_IO; apply unsigned_lit; lia|].
          split; [apply unsigned_lit; unfold szv; destruct ovb; clear - CR; lia|].
          split; [apply unsigned_lit; clear - NIR; lia|].
          split; [apply unsigned_lit; clear - P0 PVA AH; unfold ATOP_MAX in AH; lia|].
          split; [exact P0| unfold S_SC_IO; lia].
        * apply PRE0;
            [ exact (proj1 GZFR_LE) | exact DLO | exact DHI | exact SPD16 | exact TKW | exact RAE | exact FC | exact LOC4X ].
        * exact GR.
        * exact GIH.
        *  
          exact (conj RH (conj RDW (conj MSGOK (conj CP0 (conj (GZEA _ _ _ _ GHI RD) (conj SZ0L BND)))))).
        *  
          exact (conj F2 (conj SW4 ZTE4)).
        * 

          split; [| exact (prelro_sc40 (GzRdOpsP.fread_len szv niv) ltac:(clear - FLR; lia))].
          unfold GzRdOpsP.buf_pre_nl, GzReadP.buf_pre. cbv beta.
          split; [split|].
          -- destruct SB4 as ((io & S1) & _).
             exists (firstn (Z.to_nat (GzRdOpsP.fread_len szv niv)) io).
             eapply rw_cells_CB_prefix40; [exact S1|].
             apply Nat2Z.inj_le. rewrite Z2Nat.id by (clear - FLR; lia).
             change (Z.of_nat 32769) with 32769. clear - FLR. lia.
          -- intros a Ha. unfold GzReadP.in_buf in Ha. split.
             ++ intros [Hg|(b & k & _ & _ & Hk & Hr)].
                ** clear - Ha Hg HA0 Hn0 KR5 FLR. unfold S_SC_IO in *. lia.
                ** pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                                 ltac:(apply in_or_app; right; apply in_or_app; right;
                                       exact (LibBlkMap.bmap_In _ _ _ _ Hk))) as (_ & _ & _ & _ & R5).
                   clear - Ha Hr R5 FLR. unfold S_SC_IO in *. lia.
             ++ intros Sa. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepS.sched_fpS,
                  PAEF_BLOCK, PAEF_EXT in Sa.
                rewrite (unsigned_lit RATP) in Sa by (unfold RATP; lia). clear - Sa Ha FLR. unfold RATP, S_SC_IO in *. lia.
          -- intros a Ha HL. unfold GzReadP.in_buf in Ha. rewrite (unsigned_lit RATP) in HL by (unfold RATP; lia).
             clear - HL Ha FLR. unfold RATP, S_SC_IO in *. lia.
        *  
          intros a Ha. unfold GzReadP.in_buf in Ha. split.
          -- left. rewrite (unsigned_lit (ac_sp F - S_DS_FRAME)) by exact SPR0.
             clear - Ha FLR AL ALO DLO. unfold ATOP_MIN, S_SC_IO in *. lia.
          -- clear - Ha FLR AL ALO DLO ATR GZFR_LE. unfold ATOP_MIN, S_SC_IO, S_TR_FRAME, S_DS_FRAME in *. lia.
        *  
          intros a Ha. unfold GzReadP.in_buf in Ha. unfold RMalloc_iface.rclient_addr. right; left. split.
          -- clear - Ha FLR. unfold S_SC_IO in *. lia.
          -- unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. clear - Ha FLR. unfold S_SC_IO in *. lia. }
     
    cbv beta. intros [[r1 bytes1] g1] dA stA msA ((POST & ER1 & ZX & TKA & SOA & XERR40) & RF).
    destruct POST as (u0 & u1' & u2' & u3' & u4' & u5' & u6' & u7' & u8' & u9' & u10' & u11' & u12' & u13' & FRA & fcA
                      & mA & LBLA & -> & GPOST & LKA & GREPA & GRHA & GRWA & GCPA & BBA & JKA & LENA).
    cbn [fst snd] in ER1, ZX, TKA, SOA, XERR40, RF, GREPA, GRHA, GRWA, GCPA, BBA, JKA, LENA. subst ga1.
    cbv beta in RR1.
    destruct (fread_res40 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SZ0 RR1) as (R0 & RSZ & RZ0).
    assert (NTB : 0 <= Z.of_nat (GzRunS.gz_ntick es1) <= 9) by (unfold GzRdDinvS.GZFREAD_RUN_TICKS in NT1; first [ (clear - NT1; lia) | lia ]).
    assert (TKE : d_alloc_n dA = d_alloc_n d4 + Z.of_nat (GzRunS.gz_ntick es1)).
    { rewrite TKA, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; clear - WA4 AN4 RM2 NTB; lia. }
    assert (TKR : 0 <= d_alloc_n dA < 2^31) by (rewrite TKE; clear - WA4 AN4 RM2 NTB; lia).
    assert (SPR : ac_lo F <= ac_sp F - S_DS_FRAME <= GzArmCallP.gzarm_sp F)
      by (unfold GzArmCallP.gzarm_sp; clear - ALO ARS ATR; unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *; lia).
    assert (XIN : forall a, (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d4) LBL4) pv g a
                             \/ GzReadP.in_buf S_SC_IO (GzRdOpsP.fread_len szv niv) a)
                    -> in_block LBL4 a \/ (S_SC_IO <= a < S_SC_IO + GzRdOpsP.fread_len szv niv)).
    { intros a [[Ha|(b & k & _ & _ & Hk & Hr)]|Hb].
      - left. exists k0. split; [exact K0L | clear - Ha HA0 Hn0; lia].
      - left. exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact Hr].
      - right. exact Hb. }
    pose proof (GzArmCallBufP.minv_of_gz_call_post_buf hp F d4 dA s stA m4 mA c4 LA4 LBL4 LBLA _ (ac_sp F - S_DS_FRAME) fcA
                  (GzRdOpsP.fread_len szv niv) AOK SPR NL4' GPOST XIN ltac:(clear - FLR; lia) JKA ZX TKR SOA)
      as (NLA & PRA & MAGA & FCA & NDA & IDSA).
     
    pose proof RF as (Fr & nb & INC & DB & DHA & PERMA & NDA' & NBF).
    pose proof GPOST as (DPA & XPA & NDBA & IDBA).
    pose proof DPA as (MIA & STKA & RAUXA & RHA & LBRA & RPA & SYSA & ERRA & SCHA & KLA).
    assert (NBA : List.NoDup (map blk_id LBLA)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RHA) as NDX. rewrite !map_app in NDX.
      exact (NoDup_app_remove_l _ _ NDX). }
    destruct (ZliftSRefileP.refile_lbl d4 dA Fr nb LBL4 LBLA DB LBR4 LBRA ND4 NDBA NBA LKA) as (NL & ELBL & LRNL).
    assert (SELF4 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d4) LBL4) (GzStateS.gz_self g) pv 248).
    { destruct GR as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni0 & no0 & ao & pad1 & pad2 & zr1 & zr2
                      & SB & _). exact SB. }
    destruct (@GzRefileMachBufP.refile_mach_buf rc hp F d4 dA s stA m4 mA c4 LA4 LBL4 LBLA (ac_sp F - S_DS_FRAME) fcA
                slot g g1 GzRdDinvS.GZFREAD_RUN_TICKS (GzRdOpsP.fread_len szv niv) AOK SPR NL4' GPOST
                ltac:(clear - FLR; lia) SL HPG4 SELF4 PBK4 ND4 LBR4 RF) as (M2 & M3).
    set (HE5 := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |} : handle DslZlibS.zobj).
    set (HS5 := set_nthN slot (d_h dA) HE5).
    set (d5 := sd_h dA HS5).
    assert (GM1 : GzStateS.gz_mode g1 = GzStateS.gz_mode g) by (destruct GRHA as (M1 & _); rewrite M1, RD; reflexivity).
    assert (HINV5 : GzStateP.gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv gz_whinv mA
                      (LibBlkMap.bmap (d_blocks d5) LBLA) pv g1).
    { change (d_blocks d5) with (d_blocks dA).
      split; [exact GREPA|]. split.
      - intros _.
         
        assert (SZ1 : GzStateS.gz_size g1 = 0 -> GzStateS.gz_how g1 = GzStateS.LOOK /\ GzStateS.gz_again g1 = 0).
        { exact (proj1 (Sz40.gzfread_sz40 ZHooksD.G0 GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                          GzReadM.GZ_RD_FUEL szv niv g SZ0L (GzReadSzPf.rhinv_want g RH)
                          (ZHooksS.gs0 d4) (r1, bytes1, g1) gs1 RR1)). }
        assert (EA1 : GzEAKeepLoad.gz_ea g1).
        { refine (GzEAKeepLoad.gzfread_m_ear GzStateS.GZ_READ StrError.strerror_m GzReadM.GZ_RD_FUEL
                    (ZHooksS.hooksS ZHooksD.G0) GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL
                    szv niv g (ZHooksS.gs0 d4) (r1, bytes1, g1) gs1 _ RR1 _).
          - intros _. exact (GZEA _ _ _ _ GHI RD).
          - cbn [snd]. rewrite GM1. exact RD. }
        exact (GZRF mA _ pv g1 GREPA GRHA GRWA GCPA SZ1 EA1).
      - intros MW. exfalso. rewrite GM1, RD in MW. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in MW. lia. }
    pose proof (f_equal d_t ZX) as DTA. pose proof (f_equal d_arena ZX) as DAA. pose proof (f_equal d_h ZX) as DHX.
    pose proof (f_equal d_out_bytes ZX) as OBX. pose proof (f_equal d_pc ZX) as PCX. pose proof (f_equal d_fe ZX) as FEX.
    cbn in DTA, DAA, DHX, OBX, PCX, FEX.
    assert (ZT5 : ZtInvU.ztinv d5).
    { pose proof (LR_ZTINV _ _ _ _ _ LR4') as Z4.
       
      assert (EA : GzRdErrno.erange (zt_errno (d_t dA))).
      { rewrite XERR40.
        exact (GzRdErrno.gzfread_errno ZHooksD.G0 GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                 GzReadM.GZ_RD_FUEL szv niv g (ZHooksS.gs0 d4) (r1, bytes1, g1) gs1
                 ltac:(first [exact ZTE4 | (cbn [ZHooksS.gs_errno ZHooksS.gs0]; exact ZTE4)]) RR1). }
      pose proof (S_A38_proof.ztinv_t38 d4 (zt_sys (d_t dA)) (zt_errno (d_t dA)) Z4 EA) as Z4t.
      apply (HStoreKitS.ztinv_refile37 _ d5 slot HE5 Z4t).
      - unfold d5. cbn [d_t sd_h sd_t]. exact DTA.
      - unfold d5, HS5. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
      - intros z ds H. discriminate H.
      - intros z st0 H. discriminate H.
      - intros g0 Hp. unfold HE5 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
        rewrite GM1.
        pose proof Z4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
        destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right]; (split; [exact MM | exact NN]). }
    assert (LR5 : librep mA d5 (pws c4) LA4 LBLA).
    { refine (LR_REFILE_GZ m4 mA d4 d5 (pws c4) LA4 LBL4 LBLA slot g g1 (zt_sys (d_t dA)) (zt_errno (d_t dA)) Fr nb NL
                LR4' SL _ _ _ _ INC DB ELBL LRNL ND4 NDBA _ ZT5 HINV5 M2 M3).
      - exact HPG4.
      - unfold d5, HS5. cbn [d_h sd_h]. rewrite DHX, EN. reflexivity.
      - unfold d5. cbn [d_t sd_h]. exact DTA.
      - unfold d5. cbn [d_arena sd_h]. exact DAA.
      - unfold d5, HS5. cbn [d_h d_blocks sd_h]. rewrite DHX.
        unfold ZliftSRefileP.gz_refile_h in PERMA. rewrite EN in PERMA. exact PERMA. }
     
    pose proof NLA as (VA & RELA & WFA & _).
    pose proof WFA as WFA0. destruct WFA0 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHLA WHA _ _ _ _].
    assert (EINA : In e (d_h dA)) by (rewrite DHX; exact EIN).
    assert (HSRA : hs_rel hp (d_h dA) (mv_h c4)).
    { pose proof RELA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & _ & _ & H & _). exact H. }
    assert (HSR5 : hs_rel hp HS5 (mv_h c4)).
    { unfold HS5. rewrite set_nthN_set_nth. apply (HStoreKitS.hs_rel_set_nth37 hp _ _ _ HE5 h_empty HSRA).
      intros [[k p0] n0] HR. rewrite <- nthN_nth, DHX, EN in HR. unfold HE5. cbn in HR |- *.
      destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
      split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
    assert (WF5 : vm_wf d5).
    { apply HStoreKitS.vm_wf_sd_h37; [exact WFA | unfold HS5; rewrite length_set_nthN; exact WHLA |].
      unfold HS5. rewrite set_nthN_set_nth.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact WHA |].
      pose proof (proj1 (Forall_forall _ _) WHA e EINA) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE5.
      cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
    pose proof (HStoreKitS.minvnl_hstore37 hp F dA HS5 stA mA mA c4 LA4 LBLA _ [] AOK NLA (munch_refl [] mA)
                  (wmono_refl psegsS mA) MIA (Forall_nil _) (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ RELA HSR5) WF5) as NL5.
    change (sd_h dA HS5) with d5 in NL5.
     
    assert (SV5 : rw_cells psegsS mA (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply DrvAgree.rw_cells_magree; [exact MAGA | exact SV4 |]. intros a Ha. cbv beta. clear - Ha.
      unfold S_DS_SAVES_OFF in *. lia. }
    assert (LOC5 : rw_cells psegsS mA (ac_sp F - S_DS_FRAME) [CB 232 loc]).
    { eapply DrvAgree.rw_cells_magree; [exact MAGA | exact LOC4 |]. intros a Ha. cbv beta. clear - Ha. lia. }
    assert (PRA5 : presS F (winArmS F) m mA) by exact (PA_fr_lib.presS_trans F (winArmS F) m m4 mA PRA4 PRA).
    assert (ALB : d_alloc_n d4 <= d_alloc_n dA <= d_alloc_n d4 + 9) by (rewrite TKE; clear - NTB; lia).
    assert (MFA : mf 9 d4 d5) by (unfold d5; apply mf_zexit_h40; [exact ZX | exact ALB | clear; lia | exact PC4]).
    assert (MF5 : mf 9 d d5).
    { change (mf 9 d d5) with (mf (0 + 9) d d5). eapply mf_trans; [exact MF4 | exact MFA | clear; lia | clear; lia]. }
    assert (OB5 : d_out_bytes d5 = d_out_bytes d) by (unfold d5; cbn [d_out_bytes sd_h]; rewrite OBX; exact OB4).
    assert (PC5 : d_pc d5 <= d_fe d5) by (unfold d5; cbn [d_pc d_fe sd_h]; rewrite PCX, FEX; exact PC4).
    assert (RLE : r1 <= 32768).
    { destruct (Z.eq_dec szv 0) as [Z0|Z0]; [rewrite (RZ0 Z0); clear; lia|].
      assert (RS1 : r1 <= r1 * szv) by (clear - R0 SZ0 Z0; nia). clear - RS1 RSZ LENA FLR. lia. }
    assert (OVR : ovb = true -> r1 = 0).
    { intros OT. pose proof (FLZ OT) as F0. assert (SP0 : 0 < szv) by (unfold szv; rewrite OT; cbv iota; clear; lia).
      assert (RS0 : r1 * szv <= 0) by (clear - RSZ LENA F0; lia). clear - R0 SP0 RS0. nia. }
    assert (FIN : negb ovb && (0 <? r1) = true ->
              0 <= r1 * szv <= 32768 /\ r1 * szv <= Z.of_nat (length bytes1) /\ Forall (fun b => 0 <= b < 256) bytes1
              /\ u8ro psegsS mA S_SC_IO (F_fmt_fp_lib.zb (firstn (Z.to_nat (r1 * szv)) bytes1))).
    { intros _. assert (RS : 0 <= r1 * szv) by (clear - R0 SZ0; nia).
      split; [split; [exact RS | clear - RSZ LENA FLR; lia]|].
      split; [exact RSZ|].
      split; [exact (fread_bytes40 g (ZHooksS.gs0 d4) szv niv r1 bytes1 g1 gs1 _ _ _ ENT (GzBytesS.gz_ranges_bytes g GRG) RH SW4 RR1)|].
      apply u8ro_of_buf40; [exact BBA | clear - RS RSZ; lia]. }
    

    assert (C23 : forall (i : N) (g0 : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d5) h_empty) = Some (ZO_gz g0) ->
                    GzBoundS.gz_runU (d_steps d5) g0).
    { assert (AF5 : arm_frame d d5) by (eapply mf_arm_frame; [exact MF5 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (DS5 : d_steps d5 = d_steps d) by (destruct AF5; assumption).
      rewrite DS5. intros i g0 Hi Hg0.
      unfold d5, HS5 in Hg0. cbn [d_h sd_h] in Hg0. rewrite nthN_nth, set_nthN_set_nth in Hg0.
      destruct (N.eq_dec i slot) as [->|Ne].
      - rewrite nth_set_nth_same40 in Hg0 by (rewrite DHX, WHL4; clear - SL; lia).
        unfold HE5 in Hg0. cbn [h_p] in Hg0. injection Hg0 as <-.
        assert (SPRE : GzRdStepS.rd_spre g (ZHooksS.gs0 d4))
          by exact (conj (conj RH MSGOK) (conj RDW (conj CP0 (conj BND (conj SW4 F2))))).
        pose proof (GzRdStepPf.gzfread_rstep g (ZHooksS.gs0 d4) szv niv GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                      (r1, bytes1, g1) gs1 SPRE (Nat.le_refl _) (Nat.le_refl _) SZ0 NI0 LENB RR1) as (LOW1 & SUM1).
        replace (d_steps d) with ((d_steps d - 1) + 1) by (clear; lia).
        apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g1); [clear - GS1; lia | exact RU0 | exact LOW1 | exact SUM1].
      - rewrite nth_set_nth_other40 in Hg0 by (intro E; apply Ne; apply N2Nat.inj; exact E).
        rewrite <- nthN_nth, DHX in Hg0.
        first [rewrite DH4 in Hg0 | rewrite (DH4 : d_h (PA_model.flag_refill d3) = d_h d) in Hg0].
        apply (GzBoundS_proof.gz_runU_mono (d_steps d - 1) (d_steps d) g0); [clear; lia | exact (GSR i g0 Hi Hg0)]. }
     
    cbv beta iota. unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbv beta.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31d0)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31d0)))
      by (apply bv_eq; vm_compute; reflexivity).
    match goal with |- implM _ _ ?S ?Q ?MS => change (implM psegsS (tail40 ovb szv niv r1 bytes1 g1 d5) S Q MS) end.
    refine (a40_tail F d m sv loc d5 stA mA c4 LA4 LBLA pv g1 r1 bytes1 ovb cz szv niv (if ovb then 0 else clamp40 u cz) 9
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              AOK AR LSV (NL5 C23) LR5 GREPA P0 PVA SV5 LOC5 PRA5 MF5 ltac:(clear; lia) PC5 OB5 FCA
              ltac:(clear - R0 RLE; lia) OVR CR eq_refl NIR ltac:(unfold niv; destruct ovb; reflexivity) FIN).
  Qed.

  Lemma a40_wr40 :
      forall (F : actxS),
      forall (d : DS),
      forall (s : PState),
      forall (t0 : word),
      forall (t1 : word),
      forall (t2 : word),
      forall (a7 : word),
      forall (s7 : word),
      forall (s8 : word),
      forall (s9 : word),
      forall (s10 : word),
      forall (s11 : word),
      forall (t3 : word),
      forall (t4 : word),
      forall (t5 : word),
      forall (t6 : word),
      forall (sv : list word),
      forall (loc : list byte),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (m : mem),
      forall (AOK : sactx_ok F),
      forall (c : vmc),
      forall (AR : arm_room d),
      forall (LSV : length sv = 13%nat),
      forall (FC : frm0 fc),
      forall (slot : N),
      forall (e : handle zobj),
      forall (d1 : DS),
      forall (y15 : word),
      forall (y16 : word),
      let c1 : vmc := set_pc c (hget0_siteS.hget0_pcS d) in
      let pv : Z := nthN slot (pws c) 0 in
      forall (SL : (slot < 16)%N),
      forall (HK : h_kind e = K_GZ),
      forall (P0 : 0 < pv),
      let b0 : Z := if d_fe d1 <=? d_pc d1 then 0 else znth (d_prog d1) (d_pc d1) in
      let P : list byte := to_bytes (d_prog d1) in
      let c2 : vmc := set_pc c1 (u8_pc c1) in
      let d2 : DS := sd_pc d1 (u8_pc c1) in
      let u : Z := (A26D.u16D d2).1 in
      let d3 : DS := (A26D.u16D d2).2 in
      forall (m4 : mem),
      forall (y14' : word),
      let d4 : DS := (PA_model.flagD d3).2 in
      let c4 : vmc := flag_vmc (set_pc c2 (P_u16_u64.u16_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2)).2) (to_bytes (d_prog d3)) in
      forall (SV4 : rw_cells psegsS m4 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)),
      forall (LOC4 : rw_cells psegsS m4 (ac_sp F - S_DS_FRAME) [CB 232 loc]),
      forall (PRA4 : presS F (winArmS F) m m4),
      forall (MF4 : mf 0 d d4),
      forall (LA4 : list block),
      forall (LBL4 : list block),
      forall (NL4' : MemInvScNL hp F d4 s m4 c4 LA4 LBL4 (Z_to_bv 64 (zt_errno (d_t d4)))),
      forall (LR4' : librep m4 d4 (pws c4) LA4 LBL4),
      forall (WHL4 : length (d_h d4) = 16%nat),
      forall (EN : nthN slot (d_h d4) h_empty = e),
      forall (g : GzStateS.gzst),
      forall (HPG : h_p e = Some (ZO_gz g)),
      let cz : Z := u8_val c1 P mod 17 in
      forall (CR : 0 <= cz < 17),
      forall (ovb : bool),
      let szv : Z := if ovb then 4294967297 else cz in
      let niv : Z := if ovb then 4294967296 else clamp40 u cz in
      forall (NIR : 0 <= niv < 2 ^ 64),
      forall (GR : GzStateP.gzrep psegsS gz_defrep gz_infrep m4 (LibBlkMap.bmap (d_blocks d4) LBL4) pv g),
      forall (PVA : pv + 248 <= ATOP),
      forall (PC4 : d_pc d4 <= d_fe d4),
      forall (OB4 : d_out_bytes d4 = d_out_bytes d),
      forall (NRD : GzStateS.gz_mode g ≠ GzStateS.GZ_READ),
      implM psegsS (bindD (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, GzReadFuel.rd_look StrError.strerror_m) (λ G : Type, GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL szv niv g)) (λ '(r, bytes, g'), bindD (ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e)) (λ _ : (), bindD (znote ps_so set_so_ps (DslBytes.s "gz_fread size=" ++ udecZ (if ovb then 0 else szv) ++ DslBytes.s " n=" ++ udecZ (if ovb then 0 else niv) ++ DslBytes.s " ov=" ++ sdecZ (if ovb then 1 else 0) ++ DslBytes.s " rc=" ++ udecZ r ++ DslBytes.s " err=" ++ sdecZ (GzRdArmsS.gz_errS g') ++ DslBytes.s " eof=" ++ sdecZ (GzRdArmsS.gz_eofS g') ++ [10])) (λ _ : (), bindD (if negb ovb && (0 <? r) then zreport ps_so set_so_ps (DslBytes.s "  data") 0 (firstn (Z.to_nat (r * szv)) bytes) else ret ()) (λ _ : (), ret (if (r =? 0) && (ovb || negb (szv =? 0) && negb (niv =? 0)) && negb (GzRdArmsS.gz_errS g' =? Z_OK) && negb (GzRdArmsS.gz_errS g' =? Z_BUF_ERROR) then DSL_LIBERR else DSL_OK))))) d4) s (arm_postS librep hp F 40 d m sv (wz (ac_gp F)) (wz RATP)) (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31d0))) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 (if ovb then 0 else clamp40 u cz)) (Z_to_bv 64 (addr! (AddrPS.d_sc_io + 0x0))) (Z_to_bv 64 szv) (Z_to_bv 64 niv) (Z_to_bv 64 pv) y14' y15 y16 a7 (Z_to_bv 64 pv) (Z_to_bv 64 (Z.b2z ovb)) (Z_to_bv 64 (if ovb then 0 else cz)) (Z_to_bv 64 szv) (Z_to_bv 64 niv) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 (addr! (AddrPS.f_gzfread + 0x0))) fc None m4 (seg_rom psegsS)).
  Proof.
    intros F d s t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c AR LSV FC slot e d1 y15 y16 c1 pv SL HK P0 b0 P c2 d2 u d3 m4 y14' d4 c4 SV4 LOC4 PRA4 MF4 LA4 LBL4 NL4' LR4' WHL4 EN g HPG cz CR ovb szv niv NIR GR PVA PC4 OB4 NRD. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (WMD : GzStateS.gz_mode g = GzStateS.GZ_WRITE) by (eapply GzRdOpsNrP.nr_mode; [exact GR | exact NRD]).
    pose proof GR as Hrep0. unfold GzReadP.rep, GzStateP.gzrep in Hrep0.
    destruct Hrep0 as (pa & ma2 & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
    match goal with |- implM _ (bindD ?LIFT ?K ?D) ?S ?Q ?MS =>
      eapply implMD_bind with (Q1 := fun p s' ms' => implM psegsS (K (fst p) (snd p)) s' Q ms') end.
    2: { intros a d' s' ms' H. exact H. }
    apply (GzRdOpsNrP.nr_implM _ _ (0, [], g)).
    { unfold GzRdOpsM.gzfread_m. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ) eqn:E;
        [apply Z.eqb_eq in E; contradiction | reflexivity]. }
    eapply (GzRdOpsNrP.gzfread_nr_machine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m4 pv g
              pa ma2 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
      [rewrite unsigned_lit by lia; reflexivity | exact WMD | exact Hc | exact L1 | exact L2 | exact L3 | exact L4 |].
    intros a0' a4' a5' ->. cbv beta. cbn [fst snd].
    unfold ZArmsGen.hstore. apply PA_fr_lib.implMD_modify_bind. cbv beta.
     
    assert (HEe : {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := h_n e |} = e)
      by (destruct e as [ek ep en]; cbn in HK, HPG |- *; subst; reflexivity).
    rewrite HEe.
    assert (SNE : set_nthN slot (d_h d4) e = d_h d4).
    { rewrite set_nthN_set_nth. rewrite <- EN at 1. rewrite nthN_nth. apply set_nth_self40. rewrite WHL4. lia. }
    rewrite SNE, sd_h_self40.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31d0)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31d0)))
      by (apply bv_eq; vm_compute; reflexivity).
    match goal with |- implM _ _ ?S ?Q ?MS => change (implM psegsS (tail40 ovb szv niv 0 [] g d4) S Q MS) end.
    refine (a40_tail F d m sv loc d4 s m4 c4 LA4 LBL4 pv g 0 [] ovb cz szv niv (if ovb then 0 else clamp40 u cz) 0
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              AOK AR LSV NL4' LR4' GR P0 PVA SV4 LOC4 PRA4 MF4 ltac:(clear; lia) PC4 OB4 FC ltac:(clear; lia)
              (fun _ => eq_refl) CR eq_refl NIR ltac:(unfold niv; destruct ovb; reflexivity)
              ltac:(intros HN; exfalso; rewrite andb_false_r in HN; discriminate HN)).
  Qed.

  Theorem a40_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 40%N.
  Proof.
    unfold arm_stmtSx.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DI AR NB LSV SVC LOC Egp Etp FC FS GRS XK.
    

    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e].
    unfold z_stepS. cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
    replace ((28 <=? 40)%N) with true by reflexivity.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (proj1 (FS ltac:(lia)))).
    rewrite Z40S. unfold GzRdArmsS.op_gz_fread.
    destruct MI as [c MC].
     
    rewrite S_ARM_ENTRY_40. unfold wz.
    apply PA_fr_lib.implM_prefix'.
    zstep. zstep. zstep. zstep.
    apply evt_done.
     
    eapply implMD_bind.
    { eapply (HG0 gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d s m c K_GZ);
        [exact AOK | exact MC | cbn; tauto]. }
    intros w d1 s1 ms1 HPO.
    destruct HPO as (y13 & y14 & y15 & y16 & m1 & -> & -> & ED & MC1 & A0R & FOUND & MU1 & WM1 & PR1).
    cbn [fst snd] in ED, MC1, A0R, FOUND |- *.
     
    set (b0 := if d_fe d1 <=? d_pc d1 then 0 else znth (d_prog d1) (d_pc d1)).
    set (d2 := if d_fe d1 <=? d_pc d1 then d1 else sd_pc d1 (d_pc d1 + 1)).
    unfold dsl_choice.
    match goal with |- implM _ _ _ _ ?MS0 =>
      eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 17)%N, d2) /\ s' = s /\ ms' = MS0);
      [ eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d2) /\ s' = s /\ ms' = MS0);
        [ unfold dsl_u8; apply implMD_pure; apply evt_done; split; [| split; reflexivity];
          unfold b0, d2; destruct (d_fe d1 <=? d_pc d1); reflexivity
        | intros a d' s' ms' (EA & -> & ->); injection EA as -> ->;
          apply implMD_ret; apply evt_done; split; [reflexivity | split; reflexivity] ]
      | ] end.
    intros size0 d2' s2' ms2 (ES & -> & ->). injection ES as -> ->.
     
    pose proof MC1 as (LA & LBL & V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB1 & IB2 & IB3
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL1 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19
                        & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    set (c1 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    set (P := to_bytes (d_prog d1)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof WF1 as WF1c. destruct WF1c as [WP _ WPL _ WCUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL _ _ _ _ _].
    assert (WFC1 : vmc_wf c1).
    { eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1); unfold zlength in *; try lia.
      - pose proof (PA_fr_lib.arena_head_range s _ m1 _ _ _ CH1 HP1
                      ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR. lia.
      - exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V1)). }
    assert (PRE : u8_pre (ac_sp F + S_V_OFF) c1 P).
    { unfold u8_pre, VSIZE, S_V_OFF.
      unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in ARS, ATR.
      split; [exact WFC1|].
      split; [clear - A16; Z.div_mod_to_equations; lia|].
      split; [lia|].
      split; [lia|].
      split; [unfold P; rewrite PA_fr_lib.to_bytes_length, E2; reflexivity|].
      split; [rewrite E3, E5; lia|].
      split; [rewrite E5, E2; unfold zlength in *; lia|].
      split; [rewrite E1; unfold zlength in *; lia|].
      left. rewrite E1, E2. unfold zlength in *. lia. }
    assert (PB : u8ro psegsS m1 (mv_prog c1) P) by (unfold u8ro; rewrite E1; exact PAY1).
    assert (D1E : d_pc d1 = hget0_siteS.hget0_pcS d /\ d_fe d1 = d_fe d) by (rewrite ED; destruct d; split; reflexivity).
    assert (D2E : d2 = sd_pc d1 (u8_pc c1)).
    { unfold d2, u8_pc. rewrite E3, E5.
      destruct (Z.leb_spec (d_fe d1) (d_pc d1)); destruct (Z.ltb_spec (d_pc d1) (d_fe d1)); try lia;
        [rewrite S_A37_proof.sd_pc_same37; reflexivity | reflexivity]. }
    assert (UPC : d_op_off d1 <= u8_pc c1 <= d_fe d1 /\ d_pc d1 <= u8_pc c1).
    { unfold u8_pc. rewrite E3, E5. destruct (Z.ltb_spec (d_pc d1) (d_fe d1)); lia. }
    assert (U8V : u8_val c1 P = b0).
    { unfold u8_val, b0. rewrite E3, E5.
      destruct (Z.ltb_spec (d_pc d1) (d_fe d1)); destruct (Z.leb_spec (d_fe d1) (d_pc d1)); try lia; try reflexivity.
      unfold P. apply PA_fr_lib.zbyte_at_to_bytes; [exact WP | lia]. }
    clearbody d2. subst d2.
     
    eapply (PA_lib.implMD_run_bind (DslPrimD.dsl_bounded _ 4096) (A26D.boundedD 4096));
      [intros st0; apply A26D.dsl_bounded_run|].
    eapply (PA_lib.implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
    rewrite bnd40. cbn [fst snd].
     
     
    match goal with |- context [ret_pc (Z_to_bv 64 (Zpos ?p))] =>
      replace (ret_pc (Z_to_bv 64 (Zpos p))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa14)))
        by (apply bv_eq; vm_compute; reflexivity)
    end.
    apply PA_fr_lib.implM_prefix'.
    eapply (seg40_choice _ (ac_sp F + S_V_OFF) c1 P m1); [exact V1 | exact PB | exact MEMI1 | exact PRE |].
    intros m2 z10 z11 z12 V2 MI2 MU2 WM2.
    set (c2 := set_pc c1 (u8_pc c1)).
    assert (MC2 : MemInvSc librep hp F (sd_pc d1 (u8_pc c1)) s m2 c2).
    { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 (sd_pc d1 (u8_pc c1)) s m1 m2
                [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c1 c2
                AOK MC1 MU2 WM2 _ MI2 _ V2 (S_A37_proof.vm_rel_sd_pc37 _ _ _ _ _ _ REL1) _ eq_refl eq_refl _ _ _ _ _ _ _ _ _);
        try (destruct d1; reflexivity); try (destruct d1; cbn; lia).
      - unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil].
        cbn. unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. lia.
      - eapply (stk_transport_disjoint psegsS); [exact ST1 | exact MU2 | exact WM2 |].
        eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia].
      - apply S_A37_proof.vm_wf_sd_pc37; [exact WF1 | lia]. }
     
    eapply seg40_u16.
    destruct (proj1 (MemInvSc_NL librep hp F _ s m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
    eapply (S_A18_proof.u16step18 librep hp LR_FRAME LR_VM F (sd_pc d1 (u8_pc c1)) s m2 c2 LA2 LBL2);
      [exact AOK | exact NL2 | exact LR2 |].
    intros m3 w11 w12 w13 w14 UB3 NL3 LR3 KP3 PS3 MU3 WM3.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa60)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa60)))
      by (apply bv_eq; vm_compute; reflexivity).
     
    eapply seg40_flag.
    eapply (flagstep40 F _ s m3 _ LA2 LBL2 _ FR fc (ac_sp F - S_DS_FRAME)); [exact AOK | exact NL3 | exact LR3 |].
    intros m4 y1' y11' y12' y13' y14' NL4 LR4 KP4 MU4 WM4.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa6c)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa6c)))
      by (apply bv_eq; vm_compute; reflexivity).
     
    set (d2 := sd_pc d1 (u8_pc c1)) in *.
    set (d3 := snd (A26D.u16D d2)) in *.
    set (d4 := snd (PA_model.flagD d3)) in *.
    set (c4 := flag_vmc (set_pc c2 (snd (P_u16_u64.u16_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))
                 (to_bytes (d_prog d3))) in *.
    assert (MC4 : MemInvSc librep hp F d4 s m4 c4)
      by (apply MemInvSc_NL; exists LA2, LBL2; split; [exact NL4 | exact LR4]).
     
    assert (BLW : forall A cs, A + Z.of_nat (cells_size cs) <= ac_sp F ->
                    disjoint_from [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] A (Z.of_nat (cells_size cs))
                    /\ disjoint_from [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24);
                                      (ac_sp F + S_V_OFF + 576, ac_sp F + S_V_OFF + 584)] A (Z.of_nat (cells_size cs))).
    { intros A cs HA. cbn [disjoint_from]. unfold S_V_OFF. split; repeat split; try exact I; lia. }
    assert (TR4 : forall A cs, rw_cells psegsS m A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F -> rw_cells psegsS m4 A cs).
    { intros A cs H HA. destruct (BLW A cs HA) as (D1 & D2).
      eapply (rw_cells_transport psegsS); [| exact MU4 | exact WM4 | exact D2].
      eapply (rw_cells_transport psegsS); [| exact MU3 | exact WM3 | exact D1].
      eapply (rw_cells_transport psegsS); [| exact MU2 | exact WM2 | exact D1].
      eapply (rw_cells_transport psegsS); [exact H | exact MU1 | exact WM1 | exact D1]. }
    assert (SV4 : rw_cells psegsS m4 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv))
      by (apply TR4; [exact SVC | rewrite S_A37_proof.cells_size_map_C8_37, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF; lia]).
    assert (LOC4 : rw_cells psegsS m4 (ac_sp F - S_DS_FRAME) [CB 232 loc])
      by (apply TR4; [exact LOC | cbn; unfold S_DS_FRAME; lia]).
     
    assert (SPA0 : ATOP <= ac_sp F - S_DS_FRAME) by (clear - ALO ARS; unfold ARM_STACK_S in ARS; lia).
    assert (FWV1 : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winVS F a)
                     [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)])
      by (apply Forall_cons; [| apply Forall_nil]; cbn; intros a Ha; unfold winVS, S_V_OFF in *; lia).
    assert (FWV2 : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winVS F a)
                     [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F + S_V_OFF + 576, ac_sp F + S_V_OFF + 584)])
      by (apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn; intros a Ha; unfold winVS, S_V_OFF in *; lia).
    pose proof (S_A18_H.nl_heap18 hp _ _ _ _ _ _ _ _ NL2) as HP2.
    pose proof (S_A18_H.nl_heap18 hp _ _ _ _ _ _ _ _ NL3) as HP3.
    assert (PRA4 : presS F (winArmS F) m m4).
    { apply (PA_fr_lib.presS_trans F (winArmS F) m m1 m4).
      - eapply S_A37_proof.presS_mono37; [exact PR1 | intros a Ha; left; exact Ha].
      - apply (PA_fr_lib.presS_trans F (winArmS F) m1 m2 m4).
        + eapply S_A37_proof.presS_mono37; [| intros a Ha; left; exact Ha].
          eapply (S_A37_proof.presS_V_of_munch37 F s (LA ++ LBL) _ m1 m2); [exact HP1 | exact SPA0 | exact MU2 | exact WM2 | exact FWV1].
        + apply (PA_fr_lib.presS_trans F (winArmS F) m2 m3 m4).
          * eapply S_A37_proof.presS_mono37; [| intros a Ha; left; exact Ha].
            eapply (S_A37_proof.presS_V_of_munch37 F s (LA2 ++ LBL2) _ m2 m3);
              [exact HP2 | exact SPA0 | exact MU3 | exact WM3 | exact FWV1].
          * eapply S_A37_proof.presS_mono37; [| intros a Ha; left; exact Ha].
            eapply (S_A37_proof.presS_V_of_munch37 F s (LA2 ++ LBL2) _ m3 m4);
              [exact HP3 | exact SPA0 | exact MU4 | exact WM4 | exact FWV2]. }
     
    assert (PCB : d_pc d <= u8_pc c1 <= d_fe d).
    { destruct D1E as [DP DF].
      assert (d_pc d <= hget0_siteS.hget0_pcS d) by (unfold hget0_siteS.hget0_pcS; destruct (d_pc d <? d_fe d); lia).
      lia. }
    assert (ED2 : d2 = sd_pc d (u8_pc c1)) by (unfold d2; rewrite ED, S_A37_proof.sd_pc_sd_pc37; reflexivity).
    assert (MF2 : mf 0 d d2) by (rewrite ED2; apply HStoreKitS.mf_sd_pc37; exact PCB).
    assert (PC2 : d_pc d2 <= d_fe d2) by exact (PA_model.mf_pcfe _ _ _ MF2).
    assert (MF23 : mf 0 d2 d3) by exact (PA_model.prstep_mf _ _ PS3 PC2).
    assert (PC3 : d_pc d3 <= d_fe d3) by exact (PA_model.mf_pcfe _ _ _ MF23).
    assert (MF34 : mf 0 d3 d4) by exact (PA_model.flagD_mf d3 PC3).
    assert (MF4 : mf 0 d d4).
    { change (mf 0 d d4) with (mf (0 + 0) d d4). eapply mf_trans; [exact MF2 | | lia | lia].
      change (mf 0 d2 d4) with (mf (0 + 0) d2 d4). eapply mf_trans; [exact MF23 | exact MF34 | lia | lia]. }
    pose proof AR as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    subst gp tp.
     
    eapply (seg40_null _ (hget0_siteS.hget0_a0S c w) m4); [exact A0R | |].
    -  
      intros A0Z.
      destruct w as [[slot e]|].
      { exfalso. destruct FOUND as (_ & _ & _ & _ & _ & POS). lia. }
      apply evt_done. cbn [GzRdArmsS.gz_of]. apply implMD_ret. apply evt_done.
      unfold arm_postS. do 31 eexists.
      split; [reflexivity|]. split; [exact FC|]. split; [unfold DSL_SKIP; lia|].
      split; [exists c4; exact MC4|]. split; [exact SV4|]. split; [exact LOC4|]. split; [exact PRA4|].
      eapply mf_arm_frame; [exact MF4 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      intros A0NZ.
      destruct w as [[slot e]|]; [| exfalso; apply A0NZ; reflexivity].
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0).
      destruct (proj1 (MemInvSc_NL librep hp F d4 s m4 c4) MC4) as (LA4 & LBL4 & NL4' & LR4').
      pose proof NL4' as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & CB4 & AEF4 & SO4 & PAY4 & CFG4 & IB41 & IB42 & IB43 & ERR4
                          & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4).
      pose proof WF4 as WF40. destruct WF40 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL4 _ _ _ _ _].
      assert (DH4 : d_h d4 = d_h d).
      { transitivity (d_h d3); [destruct KP4 as (_ & _ & _ & H & _); first [exact H | symmetry; exact H] |].
        transitivity (d_h d2); [destruct KP3 as (_ & _ & _ & H & _); first [exact H | symmetry; exact H] |].
        unfold d2. rewrite ED. destruct d; reflexivity. }
      destruct (LR_KINDS m4 d4 (pws c4) LA4 LBL4 LR4') as (KE & KG & _).
      assert (EN : nthN slot (d_h d4) h_empty = e) by (rewrite DH4; symmetry; exact EE).
      assert (EIN : In e (d_h d4)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL4; lia).
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      pose proof (KG slot g SL ltac:(rewrite EN; exact HPG)) as GHI.
      change (pws c4) with (pws c) in GHI.
      set (pv := nthN slot (pws c) 0) in *.
      change (hget0_siteS.hget0_a0S c (Some (slot, e))) with pv in *.
       
      unfold GzRdArmsS.gz_of. rewrite HPG. cbv iota zeta.
       
      set (u := fst (A26D.u16D d2)) in *.
      set (cz := u8_val c1 P mod 17) in *.
      assert (UR : 0 <= u < 65536) by exact UB3.
      assert (CR : 0 <= cz < 17) by (apply Z.mod_pos_bound; lia).
       
      match goal with |- context [Z_to_bv 64 (Zpos ?p)] =>
        replace (Z_to_bv 64 (Zpos p)) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0xa74)))
          by (apply bv_eq; vm_compute; reflexivity)
      end.
      remember (fst (PA_model.flagD d3)) as ovb eqn:OVE.
       
      match goal with |- evt _ ?Q (MS (mkR ?y1 ?y2 ?y3 ?y4 ?y5 ?y6 ?y7 ?y8 _ _ ?y11 ?y12 ?y13 ?y14 ?y15 ?y16 ?y17 ?y18 _ _ _ _
                                         ?y23 ?y24 ?y25 ?y26 ?y27 ?y28 ?y29 ?y30 ?y31) ?FR0 _ ?fc0 None ?m0 _) =>
        enough (GEN : forall z10 z11 z12 : word,
                  evt psegsS Q (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 (Z_to_bv 64 (if ovb then 0 else clamp40 u cz)) z10 z11 z12
                                        y13 y14 y15 y16 y17 y18 (Z_to_bv 64 (Z.b2z ovb)) (Z_to_bv 64 (if ovb then 0 else cz))
                                        (Z_to_bv 64 (if ovb then 4294967297 else cz))
                                        (Z_to_bv 64 (if ovb then 4294967296 else clamp40 u cz))
                                        y23 y24 y25 y26 y27 y28 y29 y30 y31)
                                   FR0 (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x31b8))) fc0 None m0 (seg_rom psegsS)))
      end.
      { destruct ovb.
        -  
          eapply (seg40_ov _ 1 m4); [right; reflexivity | intros H; discriminate H |]. intros _. exact (GEN _ _ _).
        -  
          eapply (seg40_ov _ 0 m4); [left; reflexivity | | intros H; discriminate H]. intros _.
          eapply (seg40_clamp _ u cz m4); [exact UR | exact CR |].
          intros q10 q11 q12. exact (GEN _ _ _). }
      intros q10 q11 q12.
       
      assert (ESZ : Z.of_N (Z.to_N b0 mod 17) = cz).
      { pose proof (u8_val_range c1 P) as UR8. rewrite U8V in UR8. unfold cz. rewrite U8V.
        rewrite N2Z.inj_mod. rewrite Z2N.id by lia. reflexivity. }
      assert (ENI : Z.of_N (Z.to_N u mod 4097) = u mod 4097) by (rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
      assert (ESC : Z.of_N SC_IO = 32768) by reflexivity.
      rewrite ESZ, ENI, ESC.
      assert (ECL : (if ovb then 4294967296
                     else if negb ((if ovb then 4294967297 else cz) =? 0)
                             && (32768 <? (if ovb then 4294967297 else cz) * (u mod 4097))
                          then 32768 / (if ovb then 4294967297 else cz) else u mod 4097)
                    = (if ovb then 4294967296 else clamp40 u cz)).
      { destruct ovb; [reflexivity|]. unfold clamp40. cbv zeta.
        pose proof (Z.mod_pos_bound u 4097 ltac:(lia)) as NB'.
        destruct (Z.eqb_spec cz 0) as [Z0|Z0]; cbn [negb andb]; [reflexivity|].
        destruct (Z.ltb_spec 32768 (cz * (u mod 4097))); destruct (Z.ltb_spec (u mod 4097 * cz) 32769);
          cbn [andb]; first [reflexivity | nia]. }
      rewrite ECL.
      set (szv := if ovb then 4294967297 else cz) in *.
      set (niv := if ovb then 4294967296 else clamp40 u cz) in *.
      assert (NIR : 0 <= niv < 2^64).
      { unfold niv. destruct ovb; [clear; lia|]. unfold clamp40. cbv zeta.
        pose proof (Z.mod_pos_bound u 4097 ltac:(clear; lia)) as NB'.
        destruct (Z.eqb_spec cz 0) as [Z0|Z0]; [clear - NB'; lia|].
        destruct (u mod 4097 * cz <? 32769); [clear - NB'; lia|].
        assert (CP : 0 < cz) by (clear - CR Z0; lia).
        assert (D1 : 0 <= 32768 / cz) by (apply Z.div_pos; [clear; lia | exact CP]).
        assert (D2 : 32768 / cz <= 32768) by (apply Z.div_le_upper_bound; [exact CP | clear - CP; nia]).
        clear - D1 D2. lia. }
       
      pose proof GHI as (GR & GRD & GWR).
      pose proof (HStoreKitS.gzrep_cells37 gz_defrep gz_infrep m4 _ pv g GR)
        as (CM & CS & CW & CE & (ma & CMSG) & BIS & P0' & P248 & GRG & GMODE).
      pose proof BIS as (k0 & Hk0 & HA0 & Hn0).
      assert (K0L : In k0 LBL4) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
      assert (K0F : In k0 (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 K0F) as (KR1 & _ & KR3 & KR4 & KR5).
      assert (PVA : pv + 248 <= ATOP) by (clear - KR4 HA0 Hn0; lia).
      assert (PC4 : d_pc d4 <= d_fe d4) by exact (PA_model.mf_pcfe _ _ _ MF4).
      assert (OB4 : d_out_bytes d4 = d_out_bytes d).
      { transitivity (d_out_bytes d3); [destruct KP4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); first [exact H | symmetry; exact H] |].
        transitivity (d_out_bytes d2); [destruct KP3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); first [exact H | symmetry; exact H] |].
        unfold d2. rewrite ED. destruct d; reflexivity. }
       
      eapply seg40_fread. apply evt_done.
      destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_READ) as [RD|NRD].
      +  
        exact (a40_rd40 F d s t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c DI AR LSV FC FS GRS XK slot e d1 y15 y16 m1 SL EE HK P0 MU1 WM1 A16 ALO ARS ATR AB47 m2 MU2 WM2 LA2 LBL2 NL2 m3 KP3 PS3 MU3 WM3 m4 y14' KP4 MU4 WM4 SV4 LOC4 PRA4 ED2 PC2 MF4 RM2 LA4 LBL4 NL4' LR4' WF4 HP4 SYS4 SB4 WHL4 DH4 EN EIN g HPG GHI CR ovb NIR GR GRG k0 HA0 Hn0 K0L KR5 PVA PC4 OB4 RD).
      +  
        exact (a40_wr40 F d s t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c AR LSV FC slot e d1 y15 y16 SL HK P0 m4 y14' SV4 LOC4 PRA4 MF4 LA4 LBL4 NL4' LR4' WHL4 EN g HPG CR ovb NIR GR PVA PC4 OB4 NRD).
  Qed.

  Theorem S_A40_proof : S_A40.S_A40_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 40%N a40_core BK40 BKK40).
  Qed.
End Arm40S.
