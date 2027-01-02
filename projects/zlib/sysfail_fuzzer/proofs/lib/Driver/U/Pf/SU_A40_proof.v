(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Permutation.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzReadP GzRdOpsP GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP ZliftSExitErrnoP SysCellsP GzInHeapS GzLocaleP GzRdRunWP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP S_A40_bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRdOpsSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A18_proof SU_A57_proof SU_A57_note GzRdOpsNrSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf GzRefileMachSU HStoreKitSU GzArmCallBufSU GzRefileMachBufSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_lib PA_model PA_minv H_u16 LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError GzReadM GzReadFuel GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC U_u16_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel GzReadRun GzCloseRunS GzEAKeepLoad GzReadSzPf GzRdStepS
     GzRdStepPf GzBoundS_proof GzArmRdF2 GzRdErrno GzBytesS GzBytesL GzReadRunPd GzReadDecompBPf GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdRunW GzRdDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From stdpp Require base.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A40_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A40.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU hget0_siteSU_proof note_siteGSU report_siteGPSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2 dsl_flag_spec_r2_proof towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma S40_ENTRY_arm : SU_ARM_ENTRY 40 = S40_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma mf_sd_pc40 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_wf_sd_pc40 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc40 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc40; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.
Lemma sd_pc_h40 : forall (d : DS) x, d_h (sd_pc d x) = d_h d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma cells_size_map_C8_40 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.
Lemma choice_val40 : forall b (n : N), 0 <= b -> Z.of_N (Z.to_N b mod n) = b mod Z.of_N n.
Proof. intros b n B. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

 
Lemma bnd40 : forall d : DS, A26D.boundedD 4096 d = ((Z.to_N (fst (A26D.u16D d)) mod 4097)%N, snd (A26D.u16D d)).
Proof. intros d. unfold A26D.boundedD. destruct (A26D.u16D d) as [x d1]. reflexivity. Qed.

 
Lemma clamp_model40 : forall n c, 0 <= n -> 0 <= c ->
  clamp40U n c = (if negb (c =? 0) && (32768 <? c * n) then 32768 / c else n).
Proof.
  intros n c N C. unfold clamp40U.
  destruct (Z.eqb_spec c 0) as [->|NZ]; [reflexivity|]. cbn [negb andb].
  destruct (Z.ltb_spec (n * c) 32769) as [LT|GE]; destruct (Z.ltb_spec 32768 (c * n)) as [LT2|GE2];
    try reflexivity; exfalso; lia.
Qed.

Lemma b2z_01_40 : forall b, 0 <= Z.b2z b <= 1.
Proof. intros []; cbn; lia. Qed.

 
Lemma clamp_range40 : forall n c, 0 <= n < 4097 -> 0 <= c < 17 -> 0 <= clamp40U n c <= 32768.
Proof.
  intros n c N C. unfold clamp40U.
  destruct (Z.eqb_spec c 0) as [Z0|Z0]; [lia|].
  destruct (Z.ltb_spec (n * c) 32769); [lia|].
  assert (CP : 0 < c) by lia.
  split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia].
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

 
Definition FMT40 : list Z := str "gz_fread size=%lu n=%lu ov=%d rc=%lu err=%d eof=%d" ++ [10; 0].
Definition line40 (sz n ov r e f : Z) : list Z :=
  s"gz_fread size=" ++ udecZ sz ++ s" n=" ++ udecZ n ++ s" ov=" ++ sdecZ ov ++ s" rc=" ++ udecZ r ++ s" err=" ++ sdecZ e
  ++ s" eof=" ++ sdecZ f ++ [10].
Lemma line_renders40 : forall sz n ov r e f, 0 <= sz < 2^64 -> 0 <= n < 2^64 -> -2^31 <= ov < 2^31 -> 0 <= r < 2^64 ->
  -2^31 <= e < 2^31 -> -2^31 <= f < 2^31 ->
  renders FMT40 [PA_lu sz; PA_lu n; PA_i ov; PA_lu r; PA_i e; PA_i f] (line40 sz n ov r e f).
Proof. intros sz n ov r e f R1 R2 R3 R4 R5 R6. unfold FMT40, line40. first [ pp_zline | (pp_line; try reflexivity) ]. Qed.
Lemma line40_len : forall sz n ov r e f, 1 <= zlength (line40 sz n ov r e f) <= 239.
Proof.
  intros sz n ov r e f.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length sz) as L1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length n) as L2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length ov) as L3. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length r) as L4.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length e) as L5. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length f) as L6.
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
Lemma fmt40_static : Pf_iface.fmt_static S40_FMT FMT40 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fp_calls40 : forall sz n ov r e f,
  fp_calls (length FMT40) FMT40 [PA_lu sz; PA_lu n; PA_i ov; PA_lu r; PA_i e; PA_i f] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma what40_static : Pf_iface.str_static S40_WHAT (s"  data") = true.
Proof. vm_compute. reflexivity. Qed.
Lemma arg_i40 : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i R. cbn [Pf_iface.arg_static]. split; [exact R|].
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  apply SU_A57_note.mod64_mod32_57n.
Qed.
Lemma arg_lu40 : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof. intros u R. cbn [Pf_iface.arg_static]. split; [exact R|]. apply unsigned_lit. lia. Qed.



Local Open Scope dmd_scope.
Definition tail40U (ovb : bool) (szv niv r : Z) (bytes : list Z) (g1 : GzStateS.gzst) : MD PState bptr DslZlibS.zt DslZlibS.zobj Z :=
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

 
Local Lemma stk_store4_40 : forall (m m' : word -> option byte) lo hi q w, stk psegsUS m lo hi -> munch [(q, q + 4)] m m' ->
  wmono psegsUS m m' -> rw_cells psegsUS m' q [C4 w] -> 0 <= q -> stk psegsUS m' lo hi.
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

 
Lemma set_nth_self40 : forall {A : Type} (l : list A) n d, (n < length l)%nat -> set_nth n l (nth n l d) = l.
Proof. intros A l. induction l as [|x l IH]; intros [|n] d H; cbn in *; try lia; try reflexivity. f_equal. apply IH. lia. Qed.
Lemma sd_h_self40 : forall d : DS, sd_h d (d_h d) = d.
Proof. intros d. destruct d. reflexivity. Qed.

 
Lemma rc40_model : forall (ovb : bool) r e szv niv,
  rc40U (Z.b2z ovb) r e szv niv
  = (if (r =? 0) && (ovb || negb (szv =? 0) && negb (niv =? 0)) && negb (e =? Z_OK) && negb (e =? GzReadM.Z_BUF_ERROR)
     then DSL_LIBERR else DSL_OK).
Proof.
  intros ovb r e szv niv. unfold rc40U, DSL_LIBERR, DSL_OK. unfold Z_OK, GzReadM.Z_BUF_ERROR.
  destruct ovb; cbn [Z.b2z]; destruct (r =? 0), (szv =? 0), (niv =? 0), (e =? 0), (e =? -5); reflexivity.
Qed.

 
Lemma clamp_prod40 : forall n c, 0 <= n < 4097 -> 0 <= c < 17 -> 0 <= c * clamp40U n c <= 32768.
Proof.
  intros n c N C. unfold clamp40U.
  destruct (Z.eqb_spec c 0) as [Z0|Z0]; [subst c; lia|].
  destruct (Z.ltb_spec (n * c) 32769) as [L|L]; [nia|].
  assert (CP : 0 < c) by lia.
  pose proof (Z.mul_div_le 32768 c CP) as MD. pose proof (Z.div_pos 32768 c ltac:(lia) CP) as DP. nia.
Qed.

 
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

 
Lemma nth_set_nth_same40 {A : Type} : forall (l : list A) i v d, (i < length l)%nat -> nth i (set_nth i l v) d = v.
Proof. induction l as [|x l IH]; intros i v d H; cbn in H; [lia|]. destruct i; cbn; [reflexivity|]. apply IH; lia. Qed.
Lemma nth_set_nth_other40 {A : Type} : forall (l : list A) i j v d, j <> i -> nth j (set_nth i l v) d = nth j l d.
Proof.
  induction l as [|x l IH]; intros i j v d H; [destruct i; reflexivity|].
  destruct i, j; cbn; try reflexivity; try (exfalso; lia). apply IH; lia.
Qed.

 
Lemma runU_set40 : forall (hs : list (handle DslZlibS.zobj)) (slot : N) (he : handle DslZlibS.zobj) (s : Z),
  length hs = 16%nat -> (slot < 16)%N ->
  (forall i g, (i < 16)%N -> h_p (nthN i hs h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU s g) ->
  (forall g, h_p he = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU s g) ->
  forall i g, (i < 16)%N -> h_p (nthN i (set_nthN slot hs he) h_empty) = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_runU s g.
Proof.
  intros hs slot he s LN SL H Hhe i g Hi Hg.
  rewrite nthN_nth, set_nthN_set_nth in Hg.
  destruct (N.eq_dec i slot) as [->|NE].
  - rewrite nth_set_nth_same40 in Hg by (rewrite LN; lia). exact (Hhe g Hg).
  - rewrite nth_set_nth_other40 in Hg by (intros E; apply NE; apply N2Nat.inj; exact E).
    rewrite <- nthN_nth in Hg. exact (H i g Hi Hg).
Qed.

 
Lemma prelro_sc40U : forall len, 0 <= len <= 32769 ->
  forall m1 m2 : word -> option byte, prelro_cells0 m1 ->
    (forall x : word, ~ GzReadP.in_buf S40_SCIO len (bv_unsigned x) -> m2 x = m1 x) -> prelro_cells0 m2.
Proof.
  intros len HL m1 m2 P1 E a Ha. rewrite E; [exact (P1 a Ha)|].
  assert (U : bv_unsigned (wz a) = a).
  { try unfold wz. apply unsigned_lit. unfold PRELRO_LO, PRELRO_HI in Ha. lia. }
  rewrite U. unfold GzReadP.in_buf, PRELRO_LO, PRELRO_HI, S40_SCIO in *. lia.
Qed.

 
Lemma zliftS_ext40 : forall {A} (garb : Z -> Z -> Z) (m1 m2 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d : DS),
  m1 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = m2 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) ->
  @ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m1 d = @ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m2 d.
Proof.
  intros A garb m1 m2 d E. unfold ZHooksS.zliftS.
  match goal with |- bindD _ ?K1 d = bindD _ ?K2 d => change (K1 d d = K2 d d) end.
  cbv beta. rewrite E. reflexivity.
Qed.

 
Lemma rw_cells_CB_prefix40U : forall (m : word -> option byte) A N (bs : list byte) k, rw_cells psegsUS m A [CB N bs] ->
  (k <= N)%nat -> rw_cells psegsUS m A [CB k (firstn k bs)].
Proof.
  intros m A N bs k [[Hwf HB] HW] K. cbn in Hwf. destruct Hwf as [L _].
  cbn [cells_bytes cbytes app] in HB. rewrite app_nil_r in HB.
  apply rw_cells_of_parts.
  - cbn. split; [rewrite length_firstn; lia| exact I].
  - cbn [cells_bytes cbytes app]. rewrite app_nil_r.
    pose proof (bytes_at_slice psegsUS m A bs 0 k HB ltac:(lia)) as H. cbn [skipn] in H.
    replace (A + Z.of_nat 0) with A in H by lia. exact H.
  - eapply (wr_at_sub psegsUS m A); [exact HW| lia| cbn [cells_size csize]; lia].
Qed.

 
Lemma u8ro_of_buf40U : forall (m : word -> option byte) A (zs : list Z) k,
  rw_cells psegsUS m A [CB (length zs) (map (Z_to_bv 8) zs)] -> (k <= length zs)%nat ->
  u8ro psegsUS m A (F_fmt_fp_lib.zb (firstn k zs)).
Proof.
  intros m A zs k [[_ HB] _] K. cbn [cells_bytes cbytes app] in HB. rewrite app_nil_r in HB.
  pose proof (bytes_at_slice psegsUS m A (map (Z_to_bv 8) zs) 0 k HB ltac:(rewrite length_map; lia)) as H.
  cbn [skipn] in H. replace (A + Z.of_nat 0) with A in H by lia.
  unfold u8ro, F_fmt_fp_lib.zb. rewrite <- firstn_map. exact H.
Qed.



Lemma mf_zexit_h40 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> 0 <= k -> d_pc d <= d_fe d -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k ZX A K P. unfold ZliftSExitP.zexit_shape in ZX. rewrite ZX. destruct d.
  constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
Lemma ztinv_t40U : forall (d : DS) s e, ZtInvU.ztinv d -> - 2^31 <= e < 2^31 ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e)).
Proof.
  intros d s e H R. destruct d. destruct d_t.
  first [ (destruct H as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & _);
           exact (conj Z1 (conj Z2 (conj Z3 (conj Z4 (conj Z5 (conj Z6 (conj Z7 (conj Z8 (conj Z9 (conj Z10 (conj Z11
                    (conj Z12 R)))))))))))))
        | exact H ].
Qed.



Lemma rhinvC_of_rdW40 : forall m L p g, GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
  (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0) ->
  (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0) ->
  GzEAKeepLoad.gz_ea g -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC m L p g.
Proof.
  intros m L p g RH (WB & WQ & UI) CP0 SZ0 EA. cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC].
  repeat (apply conj; [assumption |]). first [ assumption | (unfold GzEAKeepLoad.gz_ea in EA; exact EA) ].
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

Section SU40.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis Z40S : zstepS 40%N =
    @GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
      (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
      (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).
  Hypothesis BK40S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 40%N.
  Hypothesis BKK40S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 40%N.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis REPORT : report_siteGPSU.report_siteGPSU_stmt.
  Variable GZFREAD_DEPTH_SU : Z.
   
  Hypothesis GZFR_LE : 0 <= GZFREAD_DEPTH_SU <= ARM_STACK_SU.
  Hypothesis GZFR : @GzRdOpsSU.gzfread_stmtW2_U rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GZFREAD_DEPTH_SU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
   
  Hypothesis GZOK : forall m L p g,
    GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g ->
    List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.

   
  Lemma presSU_of_munchG40 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME) ->
    GLOBALS_TOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> Wp a /\ ac_sp F - SU_DS_FRAME <= a) Wl ->
    presSU F Wp m m'.
  Proof.
    intros F Wp Wl m m' KB GT MU WM FW a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (~ Wp x \/ x < ac_sp F - SU_DS_FRAME) -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] Wr IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [F1a F1b]. destruct Hx as [Hx|Hx]; [apply Hx; exact F1a| lia]. }
    apply OUT. unfold pclientSU in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; exact H2| right| right].
    - destruct HC as (b & Hb & Hr). exact (KB b a Hb Hr).
    - unfold PRELRO_LO in HC. lia.
  Qed.

  Lemma presSU_monoG40 : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

  

  Lemma a40U_tail : forall (F : actxSU) (d : DS) (m : mem) (sv : list word) (loc : list byte)
      (d5 : DS) (s5 : PState) (m5 : mem) (c5 : vmc) (LA5 LBL5 : list block)
      (pv : Z) (g1 : GzStateS.gzst) (r : Z) (bytes : list Z) (ovb : bool) (cz szv niv s4v KT : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> arm_room d -> length sv = 13%nat ->
    MemInvSUcNL hp F d5 s5 m5 c5 LA5 LBL5 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d5))) -> librep m5 d5 (pws c5) LA5 LBL5 ->
    GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m5 (LibBlkMap.bmap (d_blocks d5) LBL5) pv g1 ->
    0 < pv -> pv mod 8 = 0 ->
    rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
    rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc] ->
    presSU F (winArmSU F) m m5 -> mf KT d d5 -> 0 <= KT <= 9 -> d_pc d5 <= d_fe d5 -> d_out_bytes d5 = d_out_bytes d ->
    frm0 fc ->
    0 <= r < 2^64 -> (ovb = true -> r = 0) -> 0 <= cz < 17 -> szv = (if ovb then 4294967297 else cz) ->
    0 <= niv < 2^64 -> s4v = (if ovb then 0 else niv) ->
    (negb ovb && (0 <? r) = true ->
       0 <= r * szv <= 32768 /\ r * szv <= Z.of_nat (length bytes) /\ Forall (fun b => 0 <= b < 256) bytes
       /\ u8ro psegsUS m5 SU_SC_IO (F_fmt_fp_lib.zb (firstn (Z.to_nat (r * szv)) bytes))) ->
    implM psegsUS (tail40U ovb szv niv r bytes g1 d5) s5 (arm_postSU librep hp F 40 d m sv (wz (ac_gp F)) (wz RATP))
      (MS (mkR (Z_to_bv 64 S40_RET_GZFR) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (if ovb then 0 else cz)) (Z_to_bv 64 r)
               a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.b2z ovb)) (Z_to_bv 64 pv) (Z_to_bv 64 s4v)
               (Z_to_bv 64 szv) (Z_to_bv 64 niv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 S40_RET_GZFR) fc None m5 (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM NOTE REPORT.
    intros F d m sv loc d5 s5 m5 c5 LA5 LBL5 pv g1 r bytes ovb cz szv niv s4v KT t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10
      s11 t3 t4 t5 t6 FR fc AOK AR LSV NL5 LR5 GR5 P0 P8 SV5 LOC5 PRA5 MF5 KTR PC5 OB5 FC5 RR OVR CR SZE NIR S4E FIN.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AR as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    pose proof NL5 as (V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & CB5 & AEF5 & SO5 & PAY5 & CFG5 & IB51 & IB52 & IB53 & ERR5
                       & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZB5).
    assert (MC5 : MemInvSUc librep hp F d5 s5 m5 c5)
      by exact (proj2 (MemInvSUc_NL librep hp F d5 s5 m5 c5) (ex_intro _ LA5 (ex_intro _ LBL5 (conj NL5 LR5)))).
     
    destruct (SU_A57_proof.gzrep_err57 psegsUS _ _ m5 _ pv g1 GR5 P0) as (ma & GEC5 & _ & _).
    pose proof (GzqRepCellsP.gzrep_gzeof_cells psegsUS _ _ m5 _ pv g1 GR5 P0) as GC5.
    pose proof GR5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GMODE & _).
    assert (MODE : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true).
    { unfold GzqLeaf.gz_mode_ok. destruct GMODE as [-> | ->]; [reflexivity| apply orb_true_r]. }
    destruct GR5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (k0 & Hk0 & HA0 & Hn0) & _).
    assert (K0F : In k0 (ac_lb F ++ LA5 ++ LBL5)).
    { apply in_or_app; right; apply in_or_app; right. exact (LibBlkMap.bmap_In _ _ _ _ Hk0). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 K0F) as (KR1 & KR2 & KR3 & KR4 & KR5).
    assert (PVA : pv + 248 <= ATOP) by lia.
    pose proof GEC5 as (_ & _ & _ & ER1 & _). unfold GzStateS.gz_s32 in ER1.
    set (ef := GzRdArmsS.gz_eofS g1).
    assert (EFR : - 2 ^ 31 <= ef < 2 ^ 31).
    { unfold ef, GzRdArmsS.gz_eofS. destruct GC5 as (_ & _ & _ & G4 & _). unfold GzStateS.gz_s32 in G4.
      destruct (GzStateS.gz_mode g1 =? GzStateS.GZ_READ); clear - G4; lia. }
    assert (EV : GzqLeaf.gzeof_val pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) = ef).
    { unfold GzqLeaf.gzeof_val, ef, GzRdArmsS.gz_eofS. rewrite (proj2 (Z.eqb_neq pv 0)) by lia. reflexivity. }
     
    destruct (SU_A57_proof.locals_C4_57 psegsUS m5 (ac_sp F - SU_DS_FRAME) loc LOC5) as (lx & ly & w0 & Llx & Lly & LC5).
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [CB 128 lx] _) LC5) as [LX5 RE5].
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [C4 w0] _) RE5) as [CW5 LY5].
    cbn [cells_size csize] in RE5, CW5, LY5.
    replace (ac_sp F - SU_DS_FRAME + Z.of_nat 128) with (ac_sp F - SU_DS_FRAME + 128) in CW5 by (clear; lia).
    replace (ac_sp F - SU_DS_FRAME + 128 + Z.of_nat 4) with (ac_sp F - SU_DS_FRAME + 132) in LY5 by (clear; lia).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
     
    eapply (ss40_s6 _ (ac_sp F - SU_DS_FRAME) (Z_to_bv 64 r) (Z_to_bv 64 pv) w0 m5 FR fc); [exact MEMI5| exact CW5|].
    intros m6 CW6 MU6 WM6 MI6.
    assert (TRH6 : forall A cs, rw_cells psegsUS m5 A cs -> A + Z.of_nat (cells_size cs) <= ATOP ->
                     (A + Z.of_nat (cells_size cs) <= ac_sp F - SU_DS_FRAME + 128 \/ ac_sp F - SU_DS_FRAME + 132 <= A) ->
                     rw_cells psegsUS m6 A cs).
    { intros A cs RC HA1 HA2. eapply (rw_cells_transport psegsUS); [exact RC| exact MU6| exact WM6|].
      cbn [disjoint_from]. split; [clear - HA2; lia| exact I]. }
    assert (GEC6 : GzqLeaf.gzerror_cells psegsUS m6 pv (GzStateS.gz_mode g1) (GzStateS.gz_err g1) (bv_unsigned (Z_to_bv 64 ma))).
    { destruct GEC5 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
      split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
      split; [apply TRH6; [exact C1| cbn [cells_size csize]; clear - PVA; lia| cbn [cells_size csize]; clear - PVA KR1 KR2 KR4 KR5 HA0 Hn0 ALO ARS AL; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia]|].
      split; [apply TRH6; [exact C2| cbn [cells_size csize]; clear - PVA; lia| cbn [cells_size csize]; clear - PVA KR1 KR2 KR4 KR5 HA0 Hn0 ALO ARS AL; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia]|].
      apply TRH6; [exact C3| cbn [cells_size csize]; clear - PVA; lia| cbn [cells_size csize]; clear - PVA KR1 KR2 KR4 KR5 HA0 Hn0 ALO ARS AL; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia]. }
    eapply (InspectUbsan.error _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g1) (GzStateS.gz_err g1)
              (bv_unsigned (Z_to_bv 64 ma)) m6 _ _).
    { exact MI6. }
    { right. split; [exact GEC6| unfold GzHandleSU.gz_ptrU; split; [exact P0| exact P8]]. }
    { right. pose proof (@ATOP_range rc) as ARG. unfold ATOP_MIN, ATOP_MAX in ARG.
      split; [clear - ALO ARS AL ARG; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia|].
      split; [clear - ATR AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      split; [clear - A16; unfold SU_DS_FRAME; Z.div_mod_to_equations; lia|].
      split; [exists (Z_to_bv 64 0); exact CW6| right; clear - PVA KR1 KR2 KR4 KR5 HA0 Hn0 ALO ARS AL; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia]. }
    { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE in NS.
      rewrite (proj2 (Z.eqb_neq pv 0)) in NS by lia.
      rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS by (clear - ALO ARS AL; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia).
      cbn in NS. discriminate NS. }
    intros m7 e11 e12 e13 STO CE7 MU7 WM7 MI7.
    replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in MU7 by (clear; lia).
    rewrite (ret_pc_even S40_RET_GZERR) by (clear; unfold S40_RET_GZERR; cbn; lia).
     
    eapply (ss40_s7 _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g1) (Z_to_bv 64 pv) _ m7 FR fc); [exact ER1| exact MI7| exact CE7|].
    assert (MU57 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m5 m7).
    { intros x Hx. rewrite (MU7 x); [apply MU6; exact Hx| exact Hx]. }
    assert (WM57 : wmono psegsUS m5 m7) by exact (wmono_trans psegsUS m5 m6 m7 WM6 WM7).
    assert (TRH7 : forall A cs, rw_cells psegsUS m5 A cs ->
                     (A + Z.of_nat (cells_size cs) <= ac_sp F - SU_DS_FRAME + 128 \/ ac_sp F - SU_DS_FRAME + 132 <= A) ->
                     rw_cells psegsUS m7 A cs).
    { intros A cs RC HA2. eapply (rw_cells_transport psegsUS); [exact RC| exact MU57| exact WM57|].
      cbn [disjoint_from]. split; [clear - HA2; lia| exact I]. }
    assert (GC7 : GzqLeaf.gzeof_cells psegsUS m7 pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1)).
    { destruct GC5 as (G1 & G2 & G3 & G4 & G5 & G6).
      split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|].
      split; [apply TRH7; [exact G5| cbn [cells_size csize]; clear - PVA KR1 KR2 KR4 KR5 HA0 Hn0 ALO ARS AL; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia]|].
      apply TRH7; [exact G6| cbn [cells_size csize]; clear - PVA KR1 KR2 KR4 KR5 HA0 Hn0 ALO ARS AL; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia]. }
    eapply (InspectUbsan.eof _ pv (GzStateS.gz_mode g1) (GzStateS.gz_past g1) m7 FR fc);
      [exact MI7| right; split; [exact GC7| unfold GzHandleSU.gz_ptrU; split; [exact P0| exact P8]]|].
    intros y11 y12. rewrite EV.
    rewrite (ret_pc_even S40_RET_GZEOF) by (clear; unfold S40_RET_GZEOF; cbn; lia).
     
    eapply ss40_s8. apply evt_done.
    unfold tail40U.
    set (szn := if ovb then 0 else szv). set (nin := if ovb then 0 else niv). set (ovz := if ovb then 1 else 0).
    change (DslBytes.s "gz_fread size=" ++ udecZ szn ++ DslBytes.s " n=" ++ udecZ nin ++ DslBytes.s " ov=" ++ sdecZ ovz
            ++ DslBytes.s " rc=" ++ udecZ r ++ DslBytes.s " err=" ++ sdecZ (GzRdArmsS.gz_errS g1) ++ DslBytes.s " eof="
            ++ sdecZ (GzRdArmsS.gz_eofS g1) ++ [10])
      with (line40 szn nin ovz r (GzStateS.gz_err g1) ef).
     
    assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F)).
    { apply (stk_store4_40 m5 m7 (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME + 128) (Z_to_bv 64 (GzStateS.gz_err g1)) ST5);
        [| exact WM57| exact CE7| clear - ALO ARS AL; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia].
      replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) by (clear; lia). exact MU57. }
    assert (V7 : VAT psegsUS m7 (ac_sp F + SU_V_OFF) c5).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V5| exact MU57| exact WM57|].
      cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME. split; [lia| exact I]. }
    assert (MC7 : MemInvSUc librep hp F d5 s5 m7 c5).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d5 d5 s5 m5 m7 _ c5 c5 AOK MC5 MU57 WM57);
        first [ exact MI7 | exact ST7 | exact V7 | exact REL5 | exact WF5 | reflexivity | apply Z.le_refl
              | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *;
                 clear - AL ALO ARS ATR AB47; lia)
              | (match goal with |- ?G => idtac "MC7_LEFT" G end; fail 1) ]. }
    assert (SZNR : 0 <= szn < 2^64) by (unfold szn; destruct ovb; clear - CR SZE; [lia| subst szv; lia]).
    assert (NINR : 0 <= nin < 2^64) by (unfold nin; destruct ovb; clear - NIR; lia).
    assert (OVR' : -2^31 <= ovz < 2^31) by (unfold ovz; destruct ovb; lia).
    assert (E9 : Z_to_bv 64 (if ovb then 0 else cz) = Z_to_bv 64 szn) by (unfold szn; rewrite SZE; destruct ovb; reflexivity).
    assert (E20 : Z_to_bv 64 s4v = Z_to_bv 64 nin) by (unfold nin; rewrite S4E; reflexivity).
    assert (E18 : Z_to_bv 64 (Z.b2z ovb) = Z_to_bv 64 ovz) by (unfold ovz; destruct ovb; reflexivity).
    rewrite E9, E20, E18.
    set (FRL := [CB 128 lx; C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 ly] ++ map C8 sv) in *.
    assert (CSF : Z.of_nat (cells_size FRL) = 352).
    { unfold FRL. pose proof (SU_A57_proof.cells_size_map_C8L57 sv) as CSV. rewrite LSV in CSV.
      rewrite cells_size_app, Nat2Z.inj_add, CSV. reflexivity. }
    assert (FR7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME) FRL).
    { unfold FRL. apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ _ _)). split.
      - apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [CB 128 lx] _)). split.
        + apply TRH7; [exact LX5| cbn [cells_size csize]; left; clear; lia].
        + apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [C4 _] [CB 116 ly])). split.
          * match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; clear; lia) end. exact CE7.
          * match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; clear; lia) end.
            apply TRH7; [exact LY5| right; clear; lia].
      - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn; unfold SU_DS_SAVES_OFF; clear; lia) end.
        apply TRH7; [exact SV5| right; unfold SU_DS_SAVES_OFF; clear; lia]. }
    assert (OB7 : d_out_bytes d5 + 239 < 2^63) by (rewrite OB5; clear - RM3; lia).
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d5 s5 m7 c5
                FMT40 (line40 szn nin ovz r (GzStateS.gz_err g1) ef)
                [PA_lu szn; PA_lu nin; PA_i ovz; PA_lu r; PA_i (GzStateS.gz_err g1); PA_i ef] S40_FMT [] FRL);
        [ exact AOK
        | exact MC7
        | exact FR7
        | rewrite CSF; unfold SU_DS_FRAME; clear; lia
        | unfold SU_DS_FRAME; clear - A16; lia
        | apply Z.le_refl
        | clear - ALO ARS; unfold SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; lia
        | cbn [u64s map app concat]; apply bytes_at_nil; clear - ALO ARS ATR AB47 A16 AL AH;
          unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
        | exact fmt40_static
        | cbn [Pf_iface.args_static Pf_iface.arg_static app];
          split; [exact (arg_lu40 _ SZNR)|]; split; [exact (arg_lu40 _ NINR)|]; split; [exact (arg_i40 _ OVR')|];
          split; [exact (arg_lu40 _ RR)|]; split; [exact (arg_i40 _ ER1)|]; split; [exact (arg_i40 _ EFR)| exact I]
        | apply line_renders40; assumption
        | apply fp_calls40
        | apply line40_len
        | apply line40_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME; clear; lia
        | exact OB7
        | exact FC5 ]. }
    cbv beta. intros [] d8 s8' ms8 PO8.
    destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                     & MC8 & FRM8 & PR78 & MU8 & WM8).
    cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
    set (L8 := line40 szn nin ovz r (GzStateS.gz_err g1) ef) in *.
    pose proof (line40_len szn nin ovz r (GzStateS.gz_err g1) ef) as LL8. fold L8 in LL8.
    set (d8 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true L8 d5) in *.
    rewrite (ret_pc_even S40_RET_NOTE) by (clear; unfold S40_RET_NOTE; cbn; lia).
     
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ _ _) FRM8) as [LOC8 SV8].
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [CB 128 lx] _) LOC8) as [LX8 RE8].
    cbn [cells_size csize] in RE8, SV8.
     
    assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
    { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 (in_or_app _ _ _ (or_introl Hb)))
        as (_ & _ & _ & R4 & _). clear - R4 Hr ALO ARS. unfold ARM_STACK_SU in *. lia. }
    assert (GT : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME) by (clear - ALO ARS AL; unfold GLOBALS_TOP, ARM_STACK_SU in *; lia).
    assert (PR57 : presSU F (winArmSU F) m5 m7).
    { eapply presSU_of_munchG40; [exact KB| exact GT| exact MU57| exact WM57|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
      split; [right; unfold winDSU, SU_DS_SAVES_OFF; clear - Hq; lia| clear - Hq; lia]. }
    assert (MF8 : mf (KT + 1) d d8).
    { eapply mf_trans; [exact MF5| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [lia| exact PC5]| lia| lia]. }
    assert (PRA8 : presSU F (winArmSU F) m m8).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA5|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR57|].
      eapply presSU_monoG40; [exact PR78| intros q X; left; exact X]. }
    assert (OVZR : 0 <= ovz < 2^64) by (unfold ovz; destruct ovb; lia).
    assert (SZVR : 0 <= szv < 2^64) by (rewrite SZE; destruct ovb; lia).
    assert (EOVZ : ovz = Z.b2z ovb) by (unfold ovz; destruct ovb; reflexivity).
    destruct (negb ovb && (0 <? r)) eqn:REPB.
    -  
      pose proof (FIN eq_refl) as (RS0 & RSL & FB & U8).
      apply andb_prop in REPB. destruct REPB as [NOV RP]. apply negb_true_iff in NOV. apply Z.ltb_lt in RP.
      assert (OVZ0 : ovz = 0) by (unfold ovz; rewrite NOV; reflexivity).
      set (k := Z.to_nat (r * szv)).
      set (p := firstn k bytes).
      assert (ZLP : zlength p = r * szv).
      { unfold p, k, zlength. rewrite length_firstn. rewrite Nat2Z.inj_min, Z2Nat.id by lia. lia. }
      assert (FBP : Forall (fun b => 0 <= b < 256) p).
      { unfold p. rewrite <- (firstn_skipn k bytes) in FB. apply Forall_app in FB. exact (proj1 FB). }
      assert (SCIO_LO : SU_SC_IO + 32769 <= ac_lo F).
      { pose proof ATOP_range as (AR1 & _).
        assert (E : (SU_SC_IO + 32769 <=? ATOP_MIN) = true) by (vm_compute; reflexivity). apply Z.leb_le in E. lia. }
      assert (SCO : (AddrUS.d___stdout_FILE + 232 <= SU_SC_IO \/ SU_SC_IO + 32769 <= AddrUS.d___stdout_FILE)
                    /\ ((addr! (AddrUS.d_stdout__buf + 0x8)) + 1024 <= SU_SC_IO
                        \/ SU_SC_IO + 32769 <= (addr! (AddrUS.d_stdout__buf + 0x8)))).
      { assert (E : (((AddrUS.d___stdout_FILE + 232 <=? SU_SC_IO) || (SU_SC_IO + 32769 <=? AddrUS.d___stdout_FILE))
                     && (((addr! (AddrUS.d_stdout__buf + 0x8)) + 1024 <=? SU_SC_IO)
                         || (SU_SC_IO + 32769 <=? (addr! (AddrUS.d_stdout__buf + 0x8)))))%bool = true)
          by (vm_compute; reflexivity).
        apply andb_true_iff in E. destruct E as [E1 E2]. apply orb_true_iff in E1. apply orb_true_iff in E2.
        split; [destruct E1 as [E1|E1]; apply Z.leb_le in E1; [left| right]; exact E1
               | destruct E2 as [E2|E2]; apply Z.leb_le in E2; [left| right]; exact E2]. }
      assert (U8P : u8ro psegsUS m8 SU_SC_IO (F_fmt_fp_lib.zb p)).
      { unfold u8ro in *. eapply (bytes_at_transport psegsUS); [| exact MU8|].
        - eapply (bytes_at_transport psegsUS); [exact U8| exact MU57|].
          unfold F_fmt_fp_lib.zb. rewrite length_map. cbn [disjoint_from].
          split; [| exact I]. clear - RS0 SCIO_LO ALO ARS ZLP. unfold zlength in ZLP. unfold ARM_STACK_SU, SU_DS_FRAME in *. lia.
        - unfold F_fmt_fp_lib.zb, note_siteGSU.noteW_GSU. rewrite length_map. cbn [disjoint_from].
          clear - RS0 SCIO_LO SCO ZLP ALO ARS. unfold zlength in ZLP. unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *.
          repeat split; try exact I; lia. }
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (ss40_s9 _ (ac_sp F - SU_DS_FRAME) ovz r szv m8 FR8 fc8); [exact OVZR| exact RR| exact SZVR| |].
      { intros [H|H]; exfalso; first [ (clear - H RP OVZ0; lia) | lia ]. }
      intros _ _.
      replace (Z_to_bv 64 (r * szv)) with (Z_to_bv 64 (zlength p)) by (rewrite ZLP; reflexivity).
      apply evt_done.
      assert (OB8 : d_out_bytes d8 + 239 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF8) as OBB. clear - OBB RM3 KTR. nia. }
      assert (SCP : 0 < SU_SC_IO /\ SU_SC_IO + 32768 < 2^64).
      { assert (E : ((0 <? SU_SC_IO) && (SU_SC_IO + 32768 <? 2^64))%bool = true) by (vm_compute; reflexivity).
        apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.ltb_lt in E1. apply Z.ltb_lt in E2. lia. }
      eapply implMD_bind.
      { eapply (REPORT librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d8 s8' m8 _
                  (DslBytes.s "  data") p S40_WHAT S40_SCIO 0 FRL);
          [ exact AOK
          | exact MC8
          | exact FRM8
          | rewrite CSF; unfold SU_DS_FRAME; clear; lia
          | unfold SU_DS_FRAME; clear - A16; lia
          | apply Z.le_refl
          | clear - ALO ARS; unfold SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; lia
          | exact what40_static
          | cbn; lia
          | lia
          | exact FBP
          | change S40_SCIO with SU_SC_IO; exact U8P
          | change S40_SCIO with SU_SC_IO; exact (proj1 SCP)
          | change S40_SCIO with SU_SC_IO; rewrite ZLP; clear - RS0 SCP; lia
          | exact OB8
          | exact FC8 ]. }
      cbv beta. intros [] d10 s10' ms10 PO10.
      destruct PO10 as (n0 & n1 & n2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & n3 & n4 & n5 & n6 & FR10 & fc10 & m10 & -> & FC10
                        & Ed10 & MC10 & FRM10 & PR810 & MU10 & WM10).
      cbn [snd] in Ed10. subst d10. cbn [snd] in MC10.
      rewrite (ret_pc_even S40_RET_REPORT) by (clear; unfold S40_RET_REPORT; cbn; lia).
      apply implMD_ret.
      eapply (ss40_s10 _ (ac_sp F - SU_DS_FRAME) m10 FR10 fc10).
      apply evt_done.
      match goal with
      | |- context [firstn 239 (report_line ?w ?e ?pp)] => set (l2 := firstn 239 (report_line w e pp)) in *
      | _ : context [firstn 239 (report_line ?w ?e ?pp)] |- _ => set (l2 := firstn 239 (report_line w e pp)) in *
      end.
      assert (LL2 : zlength l2 <= 239) by (unfold l2, zlength; rewrite length_firstn; lia).
      assert (PC8 : d_pc d8 <= d_fe d8) by (pose proof (mf_pc _ _ _ MF8); pose proof (mf_fe _ _ _ MF8); lia).
      assert (MF10 : mf (KT + 1 + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l2 d8)).
      { eapply mf_trans; [exact MF8| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [exact LL2| exact PC8]| lia| lia]. }
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ _ _) FRM10) as [LOC10 SV10].
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [CB 128 lx] _) LOC10) as [LX10 RE10].
      cbn [cells_size csize] in RE10, SV10.
      unfold arm_postSU. cbv beta iota.
      rewrite (proj2 (Z.eqb_neq r 0)) by lia. cbn [andb].
      do 31 eexists.
      split; [reflexivity|].
      split; [exact FC10|].
      split; [cbv [DSL_OK]; lia|].
      split; [eexists; exact MC10|].
      split; [match type of SV10 with rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV10
                by (unfold SU_DS_SAVES_OFF; clear; lia) end; exact SV10|].
      split; [apply SU_A57_proof.locals_merge57; [exact Llx| exact Lly|];
              apply (proj2 (Startup_kit.rw_cells_app psegsUS m10 _ [CB 128 lx] _)); split; [exact LX10|];
              match type of RE10 with rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + Z.of_nat (cells_size [CB 128 lx]))
                in RE10 by (cbn; clear; lia) end; exact RE10|].
      split; [| eapply mf_arm_frame; [exact MF10| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA8|].
      eapply presSU_monoG40; [exact PR810| intros q X; left; exact X].
    -  
      apply SU_A57_proof.implMD_ret_bind57. apply implMD_ret.
      eapply (ss40_s9 _ (ac_sp F - SU_DS_FRAME) ovz r szv m8 FR8 fc8); [exact OVZR| exact RR| exact SZVR| |].
      2: { intros FZ RNZ. exfalso. rewrite EOVZ in FZ. destruct ovb; cbn in FZ; [discriminate|].
           cbn [negb andb] in REPB. apply Z.ltb_ge in REPB. first [ (clear - REPB RNZ RR; lia) | lia ]. }
      intros _.
      eapply (ss40_rc _ (ac_sp F - SU_DS_FRAME) ovz r (GzStateS.gz_err g1) szv niv m8 FR8 fc8);
        [exact OVZR| exact RR| exact ER1| exact SZVR| exact NIR|].
      intros z23. apply evt_done.
      rewrite EOVZ, (rc40_model ovb r (GzStateS.gz_err g1) szv niv).
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [C4 _] _) RE8) as [CE8 LY8].
      cbn [cells_size csize] in CE8, LY8.
      unfold arm_postSU. cbv beta iota.
      do 31 eexists.
      split; [reflexivity|].
      split; [exact FC8|].
      split; [unfold DSL_LIBERR, DSL_OK; destruct (_ && _ && _ && _); lia|].
      split; [eexists; exact MC8|].
      split; [match type of SV8 with rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV8
                by (unfold SU_DS_SAVES_OFF; clear; lia) end; exact SV8|].
      split; [apply SU_A57_proof.locals_merge57; [exact Llx| exact Lly|];
              apply (proj2 (Startup_kit.rw_cells_app psegsUS m8 _ [CB 128 lx] _)); split; [exact LX8|];
              match type of RE8 with rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + Z.of_nat (cells_size [CB 128 lx]))
                in RE8 by (cbn; clear; lia) end; exact RE8|].
      split; [exact PRA8| eapply mf_arm_frame; [exact MF8| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]].
  Qed.

  Lemma su40_read :
    forall (F : actxSU),
    forall (d : DS),
    forall (st : PState),
    forall (ra : word),
    forall (t0 : word),
    forall (t1 : word),
    forall (t2 : word),
    forall (a0 : word),
    forall (a1 : word),
    forall (a2 : word),
    forall (a3 : word),
    forall (a4 : word),
    forall (a5 : word),
    forall (a6 : word),
    forall (a7 : word),
    forall (s2 : word),
    forall (s3 : word),
    forall (s4 : word),
    forall (s5 : word),
    forall (s6 : word),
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
    forall (AOK : suactx_ok F),
    forall (c : vmc),
    forall (MC : MemInvSUc librep hp F d st m c),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NB0 : d_nbits d = 0),
    forall (LSV : length sv = 13%nat),
    forall (SV : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)),
    forall (LOC : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 248 loc]),
    forall (FRM : frm0 fc),
    forall (FSZall : (28 <= 40)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX ∧ SysAbsentOk.sys_absent_ok (zt_sys (d_t d))),
    forall (GR : gz_roomSU d),
    forall (XK : ExitKitUS.exit_kitSU m),
    forall (FSZ : (28 <= 40)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (ALO : ATOP <= ac_lo F),
    forall (ARS : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME),
    forall (ATR : ac_sp F + SU_TR_FRAME <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (PKC : pk_cfg (ac_k F) = ac_cfg F),
    forall (slot : N),
    forall (e : handle zobj),
    forall (y1 : word),
    forall (y11 : word),
    forall (y12 : word),
    forall (y13 : word),
    forall (y14 : word),
    forall (y15 : word),
    forall (m2 : mem),
    let d2 : DS := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in
    let c2 : vmc := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in
    forall (MC2 : MemInvSUc librep hp F d2 st m2 c2),
    let pv : Z := nthN slot (pws c) 0 in
    forall (A0R : 0 <= pv < 2 ^ 64),
    forall (SL : (slot < 16)%N),
    forall (EE : e = nthN slot (d_h d) h_empty),
    forall (HK : h_kind e = K_GZ),
    forall (HPN : h_p e ≠ None),
    forall (HPA : hp (h_p e) pv),
    forall (P0 : 0 < pv),
    forall (MU2 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m2),
    forall (WM2 : wmono psegsUS m m2),
    forall (PR2 : presSU F (winVSU F) m m2),
    forall (MF2 : mf 0 d d2),
    forall (DI2 : dinv d2),
    forall (LA2 : list block),
    forall (LBL2 : list block),
    forall (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) c2),
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : vm_wf d2),
    forall (CH2 : arena_chain psegsUS m2 (mv_arena c2) (d_arena d2) LA2),
    forall (SCR2 : scratch_ok m2 d2 LA2),
    forall (HP2 : RHEAP st (ac_lb F ++ LA2 ++ LBL2) m2),
    forall (CB2 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
    forall (LR2 : librep m2 d2 (pws c2) LA2 LBL2),
    forall (AEF2 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m2 d2),
    forall (SO2 : stdout_file m2 (ps_so st)),
    let P2 : list byte := to_bytes (d_prog d2) in
    forall (PAY2 : bytes_at psegsUS m2 (ac_pay F) P2),
    forall (CFG2 : bytes_at psegsUS m2 (ac_cfg F) (to_bytes (d_cfg d2))),
    forall (IB12 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR2 : rw_cells psegsUS m2 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d2)))]),
    forall (UP2 : stdout_ptr_cells m2),
    forall (UR2 : prelro_cells0 m2),
    forall (SYS2 : TrampSysStmtSU.sys_cells m2 (zt_sys (d_t d2))),
    forall (SB2 : sbufs_cellsSU m2),
    forall (MEMI2 : mem_inv psegsUS m2),
    forall (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F)),
    forall (AUX2 : rauxv_ok m2 (ac_ab F)),
    forall (G232 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d2) g),
    forall (WFC2 : vmc_wf c2),
    forall (PRE2 : u8_pre (ac_sp F + SU_V_OFF) c2 P2),
    forall (PPOS2 : 0 < ac_pay F),
    forall (PTOP2 : ac_pay F + zlength (d_prog d2) <= ATOP),
    forall (E21 : mv_prog c2 = ac_pay F),
    forall (E22 : mv_prog_len c2 = zlength (d_prog d2)),
    forall (E23 : mv_pc c2 = d_pc d2),
    forall (E24 : mv_op_off c2 = d_op_off d2),
    forall (E25 : mv_frame_end c2 = d_fe d2),
    forall (PB2 : u8ro psegsUS m2 (mv_prog c2) P2),
    let b : Z := (A26D.u8D d2).1 in
    forall (UB3 : b = u8_val c2 (to_bytes (d_prog d2))),
    let d3 : DS := (A26D.u8D d2).2 in
    let c3 : vmc := set_pc c2 (u8_pc c2) in
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3 : vm_wf d3),
    forall (K3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d2 d3),
    forall (CH3 : A26D.choiceD 17 d2 = ((Z.to_N b mod 17)%N, d3)),
    forall (y81 : word),
    forall (y82 : word),
    forall (y83 : word),
    forall (m3 : mem),
    forall (MU3 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m2 m3),
    forall (WM3 : wmono psegsUS m2 m3),
    forall (MI3 : mem_inv psegsUS m3),
    forall (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3),
    forall (PB3 : u8ro psegsUS m3 (mv_prog c2) P2),
    forall (BR : 0 <= b < 256),
    forall (PC2 : d_pc d2 <= d_fe d2),
    forall (PS3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d2 d3),
    forall (MF3 : mf 0 d2 d3),
    forall (DI3 : dinv d3),
    forall (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)),
    forall (DST3 : d_steps d3 = d_steps d2),
    forall (KP3 : d_prog d3 = d_prog d2),
    forall (KC3 : d_cfg d3 = d_cfg d2),
    forall (KFE3 : d_fe d3 = d_fe d2),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KA3 : d_arena d3 = d_arena d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KS3 : d_sched32 d3 = d_sched32 d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (KOB3 : d_out_bytes d3 = d_out_bytes d2),
    forall (KOW3 : d_out_written d3 = d_out_written d2),
    forall (KDG3 : d_digest d3 = d_digest d2),
    forall (KTE3 : d_terse d3 = d_terse d2),
    forall (MC3 : MemInvSUc librep hp F d3 st m3 c3),
    forall (LA3 : list block),
    forall (LBL3 : list block),
    forall (NL3 : MemInvSUcNL hp F d3 st m3 c3 LA3 LBL3 (Z_to_bv 64 (zt_errno (d_t d3)))),
    forall (LR3 : librep m3 d3 (pws c3) LA3 LBL3),
    forall (m4 : mem),
    forall (z1 : word),
    forall (z11 : word),
    forall (z12 : word),
    forall (z13 : word),
    forall (z14 : word),
    forall (z15 : word),
    let u : Z := (A26D.u16D d3).1 in
    forall (U16R : 0 <= u < 65536),
    let d4 : DS := (A26D.u16D d3).2 in
    let c4 : vmc := set_pc c3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c3 (to_bytes (d_prog d3))) in
    forall (NL4 : MemInvSUcNL hp F d4 st m4 c4 LA3 LBL3 (Z_to_bv 64 (zt_errno (d_t d4)))),
    forall (LR4 : librep m4 d4 (pws c3) LA3 LBL3),
    forall (DK4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d3 d4),
    forall (PS4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d3 d4),
    forall (MU4 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m3 m4),
    forall (WM4 : wmono psegsUS m3 m4),
    forall (PC3 : d_pc d3 <= d_fe d3),
    forall (MF4 : mf 0 d3 d4),
    forall (DI4 : dinv d4),
    forall (MC4 : MemInvSUc librep hp F d4 st m4 c4),
    forall (DST4 : d_steps d4 = d_steps d3),
    forall (KP4 : d_prog d4 = d_prog d3),
    forall (KC4 : d_cfg d4 = d_cfg d3),
    forall (KFE4 : d_fe d4 = d_fe d3),
    forall (KH4 : d_h d4 = d_h d3),
    forall (KT4 : d_t d4 = d_t d3),
    forall (KA4 : d_arena d4 = d_arena d3),
    forall (KB4 : d_blocks d4 = d_blocks d3),
    forall (KS4 : d_sched32 d4 = d_sched32 d3),
    forall (KN4 : d_alloc_n d4 = d_alloc_n d3),
    forall (KOB4 : d_out_bytes d4 = d_out_bytes d3),
    forall (KOW4 : d_out_written d4 = d_out_written d3),
    forall (KDG4 : d_digest d4 = d_digest d3),
    forall (KTE4 : d_terse d4 = d_terse d3),
    forall (LA4 : list block),
    forall (LBL4 : list block),
    forall (V4m : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c4),
    forall (REL4m : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (WF4m : vm_wf d4),
    forall (CH4m : arena_chain psegsUS m4 (mv_arena c4) (d_arena d4) LA4),
    forall (SCR4 : scratch_ok m4 d4 LA4),
    forall (HP4 : RHEAP st (ac_lb F ++ LA4 ++ LBL4) m4),
    forall (CB4 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
    forall (LR4m : librep m4 d4 (pws c4) LA4 LBL4),
    forall (AEF4 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 d4),
    forall (SO4 : stdout_file m4 (ps_so st)),
    let P4 : list byte := to_bytes (d_prog d4) in
    forall (PAY4 : bytes_at psegsUS m4 (ac_pay F) P4),
    forall (CFG4 : bytes_at psegsUS m4 (ac_cfg F) (to_bytes (d_cfg d4))),
    forall (IB14 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + zlength (d_cfg d4) <= ac_pay F),
    forall (IB34 : ac_pay F + zlength (d_prog d4) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR4 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d4)))]),
    forall (UP4 : stdout_ptr_cells m4),
    forall (UR4 : prelro_cells0 m4),
    forall (SYS4 : TrampSysStmtSU.sys_cells m4 (zt_sys (d_t d4))),
    forall (SB4 : sbufs_cellsSU m4),
    forall (MEMI4 : mem_inv psegsUS m4),
    forall (ST4m : stk psegsUS m4 (ac_lo F) (ac_sp F)),
    forall (AUX4 : rauxv_ok m4 (ac_ab F)),
    forall (G234 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d4) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d4) g),
    forall (WFC4 : vmc_wf c4),
    forall (PRE4 : u8_pre (ac_sp F + SU_V_OFF) c4 P4),
    forall (PPOS4 : 0 < ac_pay F),
    forall (PTOP4 : ac_pay F + zlength (d_prog d4) <= ATOP),
    forall (E41 : mv_prog c4 = ac_pay F),
    forall (E42 : mv_prog_len c4 = zlength (d_prog d4)),
    forall (E43 : mv_pc c4 = d_pc d4),
    forall (E44 : mv_op_off c4 = d_op_off d4),
    forall (E45 : mv_frame_end c4 = d_fe d4),
    forall (EB4 : mv_bits c4 = d_bits d4),
    forall (ENB4 : mv_nbits c4 = d_nbits d4),
    forall (PB4' : u8ro psegsUS m4 (mv_prog c4) P4),
    forall (FOK4 : dsl_flag_spec_r2.flag_ok c4),
    forall (STlo4 : stk psegsUS m4 (ac_lo F) (ac_sp F - SU_DS_FRAME)),
    forall (SThi4 : stk psegsUS m4 (ac_sp F - SU_DS_FRAME) (ac_sp F)),
    let wb : bool := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d4).1 in
    forall (ovb : bool),
    forall (OVE : ovb = wb),
    forall (FV : Z.b2z ovb = dsl_flag_spec_r2.flag_val c4 (to_bytes (d_prog d4))),
    let d5 : DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d4).2 in
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 (dsl_flag_spec_r2.flag_vmc c4 (to_bytes (d_prog d4)))),
    forall (WF5 : vm_wf d5),
    forall (DK5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d4 d5),
    forall (MF5 : mf 0 d4 d5),
    forall (DI5 : dinv d5),
    forall (y51 : word),
    forall (y511 : word),
    forall (y512 : word),
    forall (y513 : word),
    forall (m5 : mem),
    forall (MU5 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F + SU_V_OFF + 576, ac_sp F + SU_V_OFF + 584); (ac_sp F - SU_DS_FRAME - 16, ac_sp F - SU_DS_FRAME)] m4 m5),
    forall (WM5 : wmono psegsUS m4 m5),
    forall (MI5 : mem_inv psegsUS m5),
    let c5 : vmc := dsl_flag_spec_r2.flag_vmc c4 P4 in
    forall (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c5),
    forall (PB5 : u8ro psegsUS m5 (mv_prog c4) P4),
    forall (STlo5 : stk psegsUS m5 (ac_lo F) (ac_sp F - SU_DS_FRAME)),
    forall (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)),
    forall (DST5 : d_steps d5 = d_steps d4),
    forall (KP : d_prog d5 = d_prog d4),
    forall (KC : d_cfg d5 = d_cfg d4),
    forall (KFE : d_fe d5 = d_fe d4),
    forall (KH : d_h d5 = d_h d4),
    forall (KT : d_t d5 = d_t d4),
    forall (KA : d_arena d5 = d_arena d4),
    forall (KB : d_blocks d5 = d_blocks d4),
    forall (KS : d_sched32 d5 = d_sched32 d4),
    forall (KN : d_alloc_n d5 = d_alloc_n d4),
    forall (KOB : d_out_bytes d5 = d_out_bytes d4),
    forall (KOW : d_out_written d5 = d_out_written d4),
    forall (KDG : d_digest d5 = d_digest d4),
    forall (KTE : d_terse d5 = d_terse d4),
    forall (MC5 : MemInvSUc librep hp F d5 st m5 c5),
    forall (SV5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)),
    forall (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc]),
    forall (PRA23 : presSU F (winArmSU F) m2 m3),
    forall (PRA34 : presSU F (winArmSU F) m3 m4),
    forall (PRA45 : presSU F (winArmSU F) m4 m5),
    forall (PRA5 : presSU F (winArmSU F) m m5),
    forall (M5 : mf 0 d d5),
    forall (MFA : arm_frame d d5),
    forall (NR : 0 <= u mod 4097 < 4097),
    forall (PVE : pv = nthN slot (pws c) 0),
    forall (DH2 : d_h d2 = d_h d),
    forall (DB2 : d_blocks d2 = d_blocks d),
    forall (DN2 : d_alloc_n d2 = d_alloc_n d),
    forall (DO2 : d_out_bytes d2 = d_out_bytes d),
    forall (DS2 : d_steps d2 = d_steps d),
    forall (DT2 : d_t d2 = d_t d),
    forall (DH5 : d_h d5 = d_h d),
    forall (DB5 : d_blocks d5 = d_blocks d),
    forall (DN5 : d_alloc_n d5 = d_alloc_n d),
    forall (DO5 : d_out_bytes d5 = d_out_bytes d),
    forall (DT5 : d_t d5 = d_t d),
    forall (DS5 : d_steps d5 = d_steps d),
    forall (MH5 : mv_h c5 = mv_h c),
    forall (PWS5 : pws c5 = pws c),
    forall (LAc : list block),
    forall (LBLc : list block),
    forall (MNLc : MemInvSUcNL hp F d5 st m5 c5 LAc LBLc (Z_to_bv 64 (zt_errno (d_t d5)))),
    forall (LRc : librep m5 d5 (pws c5) LAc LBLc),
    forall (Vc : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c5),
    forall (RELc : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WFc : vm_wf d5),
    forall (CHc : arena_chain psegsUS m5 (mv_arena c5) (d_arena d5) LAc),
    forall (SCRc : scratch_ok m5 d5 LAc),
    forall (HPc : RHEAP st (ac_lb F ++ LAc ++ LBLc) m5),
    forall (BRKc : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
    forall (AEFc : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m5 d5),
    forall (SOc : stdout_file m5 (ps_so st)),
    forall (PAYc : bytes_at psegsUS m5 (ac_pay F) (to_bytes (d_prog d5))),
    forall (CFGc : bytes_at psegsUS m5 (ac_cfg F) (to_bytes (d_cfg d5))),
    forall (B1c : blk_addr (ac_buf F) <= ac_cfg F),
    forall (B2c : ac_cfg F + zlength (d_cfg d5) <= ac_pay F),
    forall (B3c : ac_pay F + zlength (d_prog d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERRc : rw_cells psegsUS m5 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d5)))]),
    forall (SOPc : stdout_ptr_cells m5),
    forall (PREc : prelro_cells0 m5),
    forall (SYSc : TrampSysStmtSU.sys_cells m5 (zt_sys (d_t d5))),
    forall (SBc : sbufs_cellsSU m5),
    forall (MEMIc : mem_inv psegsUS m5),
    forall (STc : stk psegsUS m5 (ac_lo F) (ac_sp F)),
    forall (AUXc : rauxv_ok m5 (ac_ab F)),
    forall (GZBc : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d5) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d5) g),
    forall (KEc : ∀ e : handle zobj, In e (d_h d5) → (h_kind e = K_DEF ↔ ∃ (z : zstrm) (ds : deflate_state), h_p e = Some (ZO_def z ds)) ∧ (h_kind e = K_INF ↔ ∃ (z : zstrm) (st : inflate_state), h_p e = Some (ZO_inf z st)) ∧ (h_kind e = 0 → h_p e = None) ∧ (∃ pv : Z, hp (h_p e) pv ∧ 0 <= pv < 2 ^ 64) ∧ (h_kind e = K_RAW ↔ ∃ bs : list Z, h_p e = Some (ZO_raw bs)) ∧ (h_kind e = K_ZBUF ↔ ∃ bs : list Z, h_p e = Some (ZO_zbuf bs)) ∧ (h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g)) ∧ (h_kind e = K_FD ↔ ∃ fd : Z, h_p e = Some (ZO_fd fd))),
    forall (KGc : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d5) h_empty) = Some (ZO_gz g) → GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (d_blocks d5) LBLc) (nthN i (pws c5) 0) g),
    forall (EIN : In e (d_h d5)),
    forall (KGZ : h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g)),
    forall (g : GzStateS.gzst),
    forall (HPG : h_p e = Some (ZO_gz g)),
    forall (HPGc : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_gz g)),
    forall (EN5 : nthN slot (d_h d5) h_empty = e),
    forall (HINVc : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (d_blocks d5) LBLc) pv g),
    forall (GRH : GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m5 (LibBlkMap.bmap (d_blocks d5) LBLc) pv g),
    forall (GRD : GzStateS.gz_mode g = GzStateS.GZ_READ → OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC m5 (LibBlkMap.bmap (d_blocks d5) LBLc) pv g),
    forall (GWR : GzStateS.gz_mode g = GzStateS.GZ_WRITE → GzStateS.gz_have g = 0 ∧ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (d_blocks d5) LBLc) pv g),
    forall (pa0 : Z),
    forall (ma0 : Z),
    forall (ia0 : Z),
    forall (oa0 : Z),
    forall (nx0 : Z),
    forall (st00 : Z),
    forall (jk0 : Z),
    forall (hw0 : Z),
    forall (ef0 : Z),
    forall (rs0 : Z),
    forall (fn0 : Z),
    forall (ni00 : Z),
    forall (no00 : Z),
    forall (ao0 : Z),
    forall (pd10 : list byte),
    forall (pd20 : list byte),
    forall (zr10 : list byte),
    forall (zr20 : list byte),
    forall (k0 : block),
    forall (Hk0 : LibBlkMap.bmap (d_blocks d5) LBLc (GzStateS.gz_self g) = Some k0),
    forall (HA0 : blk_addr k0 = pv),
    forall (Hn0 : 248 <= blk_size k0),
    forall (K0F : In k0 (ac_lb F ++ LAc ++ LBLc)),
    forall (KR1 : 0 < blk_addr k0),
    forall (KR2 : blk_addr k0 mod 16 = 0),
    forall (KR3 : 0 <= blk_size k0),
    forall (KR4 : blk_addr k0 + blk_size k0 <= ATOP),
    forall (KR5 : blk_addr k0 + blk_size k0 <= AddrUS.img_lo ∨ AddrUS.img_hi <= blk_addr k0),
    forall (PVA : pv + 248 <= ATOP),
    forall (PTR : 0 < pv ∧ pv mod 8 = 0),
    let cz : Z := b mod 17 in
    forall (CR : 0 <= cz < 17),
    forall (w10 : word),
    forall (w11 : word),
    forall (w12 : word),
    forall (ESC : Z.of_N SC_IO = 32768),
    let szv : Z := if ovb then 4294967297 else cz in
    let niv : Z := if ovb then 4294967296 else clamp40U (u mod 4097) cz in
    forall (ECL : (if ovb then 4294967296 else if negb (szv =? 0) && (32768 <? szv * (u mod 4097)) then 32768 / szv else u mod 4097) = niv),
    forall (NIR : 0 <= niv < 2 ^ 64),
    forall (RD : GzStateS.gz_mode g = GzStateS.GZ_READ),
    implM psegsUS (bindD (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, GzReadFuel.rd_look StrError.strerror_m) (λ G : Type, GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL szv niv g)) (λ '(r, bytes, g'), bindD (ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e)) (λ _ : (), bindD (znote ps_so set_so_ps (s "gz_fread size=" ++ udecZ (if ovb then 0 else szv) ++ s " n=" ++ udecZ (if ovb then 0 else niv) ++ s " ov=" ++ sdecZ (if ovb then 1 else 0) ++ s " rc=" ++ udecZ r ++ s " err=" ++ sdecZ (GzRdArmsS.gz_errS g') ++ s " eof=" ++ sdecZ (GzRdArmsS.gz_eofS g') ++ [10])) (λ _ : (), bindD (if negb ovb && (0 <? r) then zreport ps_so set_so_ps (s "  data") 0 (firstn (Z.to_nat (r * szv)) bytes) else ret ()) (λ _ : (), ret (if (r =? 0) && (ovb || negb (szv =? 0) && negb (niv =? 0)) && negb (GzRdArmsS.gz_errS g' =? Z_OK) && negb (GzRdArmsS.gz_errS g' =? Z_BUF_ERROR) then DSL_LIBERR else DSL_OK))))) d5) st (arm_postSU librep hp F 40 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S40_RET_GZFR) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (if ovb then 0 else cz)) (Z_to_bv 64 S40_SCIO) (Z_to_bv 64 szv) (Z_to_bv 64 niv) (Z_to_bv 64 pv) z14 z15 a6 a7 (Z_to_bv 64 (Z.b2z ovb)) (Z_to_bv 64 pv) (Z_to_bv 64 (if ovb then 0 else clamp40U (u mod 4097) cz)) (Z_to_bv 64 szv) (Z_to_bv 64 niv) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrUS.f_gzfread) fc None m5 (seg_rom psegsUS)).
  Proof.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZall GR XK FSZ A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 DI2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 P2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 G232 WFC2 PRE2 PPOS2 PTOP2 E21 E22 E23 E24 E25 PB2 b UB3 d3 c3 REL3 WF3 K3 CH3 y81 y82 y83 m3 MU3 WM3 MI3 V3 PB3 BR PC2 PS3 MF3 DI3 ST3 DST3 KP3 KC3 KFE3 KH3 KT3 KA3 KB3 KS3 KN3 KOB3 KOW3 KDG3 KTE3 MC3 LA3 LBL3 NL3 LR3 m4 z1 z11 z12 z13 z14 z15 u U16R d4 c4 NL4 LR4 DK4 PS4 MU4 WM4 PC3 MF4 DI4 MC4 DST4 KP4 KC4 KFE4 KH4 KT4 KA4 KB4 KS4 KN4 KOB4 KOW4 KDG4 KTE4 LA4 LBL4 V4m REL4m WF4m CH4m SCR4 HP4 CB4 LR4m AEF4 SO4 P4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4m AUX4 G234 WFC4 PRE4 PPOS4 PTOP4 E41 E42 E43 E44 E45 EB4 ENB4 PB4' FOK4 STlo4 SThi4 wb ovb OVE FV d5 REL5 WF5 DK5 MF5 DI5 y51 y511 y512 y513 m5 MU5 WM5 MI5 c5 V5 PB5 STlo5 ST5 DST5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC5 SV5 LOC5 PRA23 PRA34 PRA45 PRA5 M5 MFA NR PVE DH2 DB2 DN2 DO2 DS2 DT2 DH5 DB5 DN5 DO5 DT5 DS5 MH5 PWS5 LAc LBLc MNLc LRc Vc RELc WFc CHc SCRc HPc BRKc AEFc SOc PAYc CFGc B1c B2c B3c ERRc SOPc PREc SYSc SBc MEMIc STc AUXc GZBc KEc KGc EIN KGZ g HPG HPGc EN5 HINVc GRH GRD GWR pa0 ma0 ia0 oa0 nx0 st00 jk0 hw0 ef0 rs0 fn0 ni00 no00 ao0 pd10 pd20 zr10 zr20 k0 Hk0 HA0 Hn0 K0F KR1 KR2 KR3 KR4 KR5 PVA PTR cz CR w10 w11 w12 ESC szv niv ECL NIR RD.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
     
    destruct (GRD RD) as (RH & RWQ & RUI & RWB & CP0 & SZ0L & EA0).
    pose proof (HStoreKitSU.gzrep_cells37U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m5 _ pv g GRH)
      as (CM & CS & CW & CE & (ma & CMSG) & BIS & P0' & P248 & GRG & GMODE).
    pose proof (LR_BLKS m5 _ (pws c5) LAc LBLc LRc) as (PBK5 & LBR5).
    pose proof (di_ids _ DI5) as [LT5 ND5].
    assert (NB5 : List.NoDup (map blk_id LBLc)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HPc) as NDA.
      rewrite !map_app in NDA. exact (NoDup_app_remove_l _ _ (NoDup_app_remove_l _ _ NDA)). }
    pose proof (GzInHeapS.gz_in_heap_slotS d5 (ac_lb F ++ LAc) LBLc slot g HPGc ND5 PBK5 LBR5 NB5) as GIH.
    assert (GND : List.NoDup (GzStateS.gz_blks g))
      by (destruct GIH as [X _]; exact (proj1 (stdpp.base.NoDup_ListNoDup _) X)).
    assert (SW5 : SysState.sys_wf (zt_sys (d_t d5))) by exact (SysCellsP.sys_cells_wf _ _ _ _ SYSc).
    destruct (FSZall ltac:(lia)) as (FS40 & ABS40).
     
    assert (F2 : SysState.desc_of (zt_sys (d_t d5)) (GzStateS.gz_fd g) <> None ->
                 SysState.s_size (zt_sys (d_t d5)) <= GzReadM.GZ_RD_FILE_MAX).
    { intros DOP. rewrite DT5 in DOP |- *. exact (GzArmRdF2.rd_f2_of_guard _ (GzStateS.gz_fd g) FS40 ABS40 DOP). }
     
    assert (ZTE5 : - 2^31 <= DslZlibS.zt_errno (d_t d5) < 2^31).
    { pose proof (LR_ZTINV _ _ _ _ _ LRc) as ZI5.
      destruct ZI5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact E. }
    assert (LOC5X : GzLocaleP.LOCALE_OK psegsUS m5 (Z_to_bv 64 RATP))
      by exact (LocalePresSU.LOCALE_OK_presSU F (winArmSU F) m m5 PRA5 (proj2 (proj2 XK))).
    assert (RAE : bv_unsigned (Z_to_bv 64 S40_RET_GZFR) mod 2 = 0) by (clear; unfold S40_RET_GZFR; vm_compute; reflexivity).
    assert (SCIO_LO : SU_SC_IO + 32769 <= ac_lo F).
    { pose proof ATOP_range as (AR1 & _).
      assert (E : (SU_SC_IO + 32769 <=? ATOP_MIN) = true) by (vm_compute; reflexivity). apply Z.leb_le in E.
      first [ (clear - AR1 E ALO AL; lia) | lia ]. }
    assert (SCB : 0 < S40_SCIO /\ AddrUS.img_lo <= S40_SCIO /\ S40_SCIO + 32769 <= AddrUS.img_hi) by (unfold S40_SCIO; lia).
    pose proof (vw_alloc_n _ WFc) as WA5.
     
    assert (ENT : GzRdDinvS.rd_entry g).
    { split; [exact (GZOK _ _ _ _ HINVc GND)|]. intros _. exact (conj RWQ (conj RUI RWB)). }
    assert (RDW : GzReadRun.gz_rdW g) by exact (conj RWB (conj RWQ RUI)).
    assert (MSGOK : GzReadRun.gz_msgok g).
    { intros EM. destruct GRH as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni0 & no0 & ao & pad1 & pad2
                                  & zr1 & zr2 & _ & _ & _ & _ & _ & _ & _ & (_ & _ & MOK & _) & _).
      unfold GzStateP.msg_ok in MOK. destruct (GzStateS.gz_msg g) as [|b0' s0']; [reflexivity|].
      destruct MOK as (NE & _). contradiction (NE EM). }
     
    pose proof GR as (GS1 & GSR).
    assert (STP : 0 <= d_steps d - 1 <= GzBoundS.GZ_STEPS_MAX).
    { pose proof (di_wf _ DI) as WFd. pose proof (vw_steps _ WFd) as STV1. pose proof (vw_budget _ WFd) as STV2.
      pose proof (vw_step_max _ WFd) as STV3.
      unfold GzBoundS.GZ_STEPS_MAX. clear - GS1 STV1 STV2 STV3. lia. }
    assert (BND : GzBoundS.gz_bndU g) by exact (GzBoundS_proof.gz_runU_bnd _ g STP (GSR slot g SL HPGd)).
     
    assert (SZ0 : 0 <= szv) by (unfold szv; destruct ovb; clear - CR; lia).
    assert (SZR : 0 <= szv < 2^64) by (unfold szv; destruct ovb; clear - CR; lia).
    assert (NI0 : 0 <= niv) by (clear - NIR; lia).
    assert (CLB : ovb = false -> 0 <= szv * niv <= 32768).
    { intros OF. unfold szv, niv. rewrite OF. cbv iota. apply clamp_prod40; [exact NR | exact CR]. }
    assert (LENB : szv * niv <= GzReadM.GZ_RD_LEN_MAX \/ 2 ^ 64 <= szv * niv).
    { destruct ovb eqn:OB.
      - right. unfold szv, niv. cbv iota. clear. lia.
      - left. pose proof (CLB eq_refl) as C. unfold GzReadM.GZ_RD_LEN_MAX. clear - C. lia. }
    assert (FLR : 0 <= GzRdOpsP.fread_len szv niv <= 32768).
    { unfold GzRdOpsP.fread_len.
      destruct ((szv =? 0) || (szv * niv <? 2 ^ 64)) eqn:E; [| clear; lia].
      destruct ovb eqn:OB.
      - exfalso. unfold szv, niv in E. cbv iota in E. vm_compute in E. discriminate E.
      - exact (CLB eq_refl). }
    assert (FLZ : ovb = true -> GzRdOpsP.fread_len szv niv = 0).
    { intros OT. unfold GzRdOpsP.fread_len, szv, niv. rewrite OT. reflexivity. }
     
    destruct (run40 g szv niv ENT SZ0 NI0) as [j RUNL].
    destruct (RUNL (ZHooksS.gs0 d5) SW5)
      as (ga1 & gs1 & es1 & RR1 & RLG & RSC & RCF & REV & TK1 & NT1 & RRQ & RPK & RSW & RREL).
     
    pose proof (GZFR pv g S40_SCIO szv niv GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) (Nat.le_refl _) (Nat.le_refl _) LENB)
      as CT.
    unfold GzRdOpsP.rdo_contractKB, GzRdOpsP.rdo_contractBX in CT.
    assert (RMT : d_alloc_n d5 + GzRdOpsP.GZFREAD_TICKS_W < 2^31).
    { unfold GzRdOpsP.GZFREAD_TICKS_W. rewrite DN5. clear - RM2. lia. }
    pose proof (@GzArmCallSU.minv_gz_call_pre_roomU rc librep hp F d5 st m5 c5 LAc LBLc (ac_sp F - SU_DS_FRAME)
                  GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W (Z_to_bv 64 S40_RET_GZFR) fc AOK MNLc LRc LR_BLKS DI5 RMT)
      as PRE0.
    eapply implMD_bind.
    { eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free psegsUS _ ZHooksD.G0 _ snd
                (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept) GzRdDinvS.GZFREAD_RUN_TICKS j d5 slot g st).
      - exact RUNL.
      - intros a kept PK. exact PK.
      - exact SW5.
      - exact HPGc.
      - exact PBK5.
      - exact ND5.
      - exact LT5.
      - clear - WA5. lia.
      - unfold GzRdDinvS.GZFREAD_RUN_TICKS. clear - WA5. lia.
      - eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsUS _ ZHooksD.G0 _ d5 ga1 gs1 st); [exact RR1|].
        match goal with |- implM _ (ZHooksS.zliftS _ _ _ ?M _) _ _ _ =>
          rewrite (zliftS_ext40 ZHooksD.G0 M (fun hk => GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h)
                     (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL)
                     hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL szv niv g) d5)
        end.
        2: reflexivity.
        assert (TKW : 0 <= GzRdOpsP.GZFREAD_TICKS_W <= ARM_TICKS_MAX)
          by (unfold GzRdOpsP.GZFREAD_TICKS_W, ARM_TICKS_MAX; lia).
        assert (DLO : ac_lo F + GZFREAD_DEPTH_SU <= ac_sp F - SU_DS_FRAME)
          by (clear - GZFR_LE ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia).
        assert (DHI : ac_sp F - SU_DS_FRAME <= GzArmCallSU.gzarm_spU F) by (unfold GzArmCallSU.gzarm_spU; lia).
        assert (SPD16 : (ac_sp F - SU_DS_FRAME) mod 16 = 0)
          by (unfold SU_DS_FRAME; clear - A16; Z.div_mod_to_equations; lia).
        assert (SPR0 : 0 <= ac_sp F - SU_DS_FRAME < 2^64)
          by (clear - ALO ARS ATR AB47 AL SCIO_LO SCB; unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME, ATOP_MIN in *; lia).
        eapply (CT d5 st (ac_lb F ++ LAc) LBLc m5).
        *  
          split; [apply unsigned_lit; clear - SCB; lia|].
          split; [apply unsigned_lit; exact SZR|].
          split; [apply unsigned_lit; clear - NIR; lia|].
          split; [apply unsigned_lit; clear - P0 PVA AH; unfold ATOP_MAX in AH; lia|].
          split; [exact P0| exact (proj1 SCB)].
        * apply PRE0;
            [ clear - GZFR_LE; lia | exact DLO | exact DHI | exact SPD16 | exact TKW | exact RAE | exact FRM | exact LOC5X ].
        * exact GRH.
        * exact GIH.
        *  
          exact (conj (PTR : GzHandleSU.gz_ptrU pv) (conj RH (conj RDW (conj MSGOK (conj CP0 (conj EA0 (conj SZ0L BND))))))).
        *  
          exact (conj F2 (conj SW5 ZTE5)).
        * 

          assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv)).
          { clear - HA0 Hn0 KR4 KR5. lia. }
          split; [rewrite (unsigned_lit RATP) by (unfold RATP; lia); unfold RATP; first [ reflexivity | (vm_compute; reflexivity) ]|].
          split; [| exact (prelro_sc40U (GzRdOpsP.fread_len szv niv) ltac:(clear - FLR; lia))].
          unfold GzRdOpsP.buf_pre_nl, GzReadP.buf_pre. cbv beta.
          split; [split|].
          -- destruct SBc as ((io & IO5) & _).
             exists (firstn (Z.to_nat (GzRdOpsP.fread_len szv niv)) io).
             change S40_SCIO with SU_SC_IO.
             eapply rw_cells_CB_prefix40U; [exact IO5|].
             apply Nat2Z.inj_le. rewrite Z2Nat.id by (clear - FLR; lia).
             change (Z.of_nat 32769) with 32769. clear - FLR. lia.
          -- intros a Ha. unfold GzReadP.in_buf in Ha. split.
             ++ intros GF. destruct GF as [Ha2|(bx & k & Hb & Hbs & Hk & Ha2)].
                ** unfold S40_SCIO in *. clear - Ha Ha2 PVR SCB FLR. lia.
                ** pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KIN.
                   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPc
                                 ltac:(apply in_or_app; right; apply in_or_app; right; exact KIN)) as (_ & _ & _ & R4 & R5).
                   unfold S40_SCIO in *. clear - Ha Ha2 R5 SCB FLR. lia.
             ++ unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepSU.sched_fpSU, PAEF_BLOCK, PAEF_EXT.
                rewrite (unsigned_lit RATP) by (unfold RATP; lia).
                unfold RATP, S40_SCIO in *. clear - Ha FLR. lia.
          -- intros a Ha. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold GzReadP.in_buf in Ha.
             unfold RATP, S40_SCIO in *. clear - Ha FLR. lia.
        *  
          intros a Ha. unfold GzReadP.in_buf in Ha. change S40_SCIO with SU_SC_IO in Ha.
          rewrite (unsigned_lit (ac_sp F - SU_DS_FRAME)) by exact SPR0.
          split; [left; clear - Ha FLR SCIO_LO DLO; lia| clear - Ha FLR SCIO_LO ALO ARS ATR; unfold ARM_STACK_SU, SU_DS_FRAME, SU_TR_FRAME in *; lia].
        *  
          intros a Ha. unfold GzReadP.in_buf in Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr. right; left.
          split; [unfold S40_SCIO in *; clear - Ha FLR SCB; lia|].
          unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, S40_SCIO in *. clear - Ha FLR. lia. }
     
    cbv beta. intros [[r1 bytes1] g1] d6 st6 ms6 ((POST & ER1 & ZX & TKA & SOA & XERR) & RF).
    destruct POST as (u0 & u1' & u2' & u3' & u4' & u5' & u6' & u7' & u8' & u9' & u10' & u11' & u12' & u13' & FR6 & fc6
                      & m6 & LBL6 & -> & GPOST & LK6 & GREP6 & GRH6 & GRW6 & GCP6 & BB6 & JK6 & LEN6).
    cbn [fst snd] in ER1, ZX, TKA, SOA, XERR, RF, GREP6, GRH6, GRW6, GCP6, BB6, JK6, LEN6. subst ga1.
    cbv beta in RR1.
    destruct (fread_res40 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SZ0 RR1) as (R0 & RSZ & RZ0).
    assert (NTB : 0 <= Z.of_nat (GzRunS.gz_ntick es1) <= 9) by (unfold GzRdDinvS.GZFREAD_RUN_TICKS in NT1; lia).
    assert (TKE : d_alloc_n d6 = d_alloc_n d5 + Z.of_nat (GzRunS.gz_ntick es1)).
    { rewrite TKA, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; clear - WA5 DN5 RM2 NTB; lia. }
    assert (TKR : 0 <= d_alloc_n d6 < 2^31) by (rewrite TKE; clear - WA5 DN5 RM2 NTB; lia).
    assert (SPR : ac_lo F <= ac_sp F - SU_DS_FRAME <= GzArmCallSU.gzarm_spU F)
      by (unfold GzArmCallSU.gzarm_spU; clear - ALO ARS ATR; unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *; lia).
    assert (XIN : forall a, (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d5) LBLc) pv g a
                             \/ GzReadP.in_buf S40_SCIO (GzRdOpsP.fread_len szv niv) a)
                    -> in_block LBLc a \/ (SU_SC_IO <= a < SU_SC_IO + GzRdOpsP.fread_len szv niv)).
    { intros a [[Ha|(bx & k & _ & _ & Hk & Hr)]|Hb].
      - left. exists k0. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk0) | clear - Ha HA0 Hn0; lia].
      - left. exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact Hr].
      - right. exact Hb. }
    pose proof (@GzArmCallBufSU.minv_of_gz_call_post_bufU rc hp F d5 d6 st st6 m5 m6 c5 LAc LBLc LBL6 _ (ac_sp F - SU_DS_FRAME)
                  fc6 (GzRdOpsP.fread_len szv niv) AOK SPR MNLc GPOST XIN ltac:(clear - FLR; lia) JK6 ZX TKR SOA)
      as (NL6 & PRA56 & MAG6 & FC6 & ND6 & IDS6).
     
    pose proof RF as (Fr & nb & INC & DB & DH6 & PERM6 & ND6' & NBF).
    pose proof GPOST as (DP6 & XP6 & NDB6 & IDB6).
    pose proof DP6 as (MI6 & STK6 & RAUX6 & RH6 & LBR6 & RP6 & SYS6 & ERR6 & SCH6 & KL6).
    assert (NB6 : List.NoDup (map blk_id LBL6)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH6) as NDX.
      rewrite !map_app in NDX. exact (NoDup_app_remove_l _ _ NDX). }
    destruct (ZliftSRefileP.refile_lbl d5 d6 Fr nb LBLc LBL6 DB LBR5 LBR6 ND5 NDB6 NB6 LK6) as (NL & ELBL & LRNL).
    assert (SELF5 : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d5) LBLc) (GzStateS.gz_self g) pv 248).
    { destruct GRH as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni0 & no0 & ao & pad1 & pad2 & zr1 & zr2
                       & SB & _). exact SB. }
    destruct (@GzRefileMachBufSU.refile_mach_bufU rc hp F d5 d6 st st6 m5 m6 c5 LAc LBLc LBL6 (ac_sp F - SU_DS_FRAME) fc6
                slot g g1 GzRdDinvS.GZFREAD_RUN_TICKS (GzRdOpsP.fread_len szv niv) AOK SPR MNLc GPOST
                ltac:(clear - FLR; lia) SL HPGc SELF5 PBK5 ND5 LBR5 RF) as (M2 & M3).
    set (HE6 := {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |} : handle DslZlibS.zobj).
    set (HS6 := set_nthN slot (d_h d6) HE6).
    set (d7 := sd_h d6 HS6).
    assert (GM1 : GzStateS.gz_mode g1 = GzStateS.gz_mode g) by (destruct GRH6 as (M1 & _); rewrite M1, RD; reflexivity).
    assert (HINV7 : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m6 (LibBlkMap.bmap (d_blocks d7) LBL6) pv g1).
    { change (d_blocks d7) with (d_blocks d6).
      split; [exact GREP6|]. split.
      - intros _.
         
        assert (SZ1 : GzStateS.gz_size g1 = 0 -> GzStateS.gz_how g1 = GzStateS.LOOK /\ GzStateS.gz_again g1 = 0).
        { exact (proj1 (Sz40.gzfread_sz40 ZHooksD.G0 GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                          GzReadM.GZ_RD_FUEL szv niv g SZ0L (GzReadSzPf.rhinv_want g RH)
                          (ZHooksS.gs0 d5) (r1, bytes1, g1) gs1 RR1)). }
        assert (EA1 : GzEAKeepLoad.gz_ea g1).
        { refine (GzEAKeepLoad.gzfread_m_ear GzStateS.GZ_READ StrError.strerror_m GzReadM.GZ_RD_FUEL
                    (ZHooksS.hooksS ZHooksD.G0) GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL
                    szv niv g (ZHooksS.gs0 d5) (r1, bytes1, g1) gs1 _ RR1 _).
          - intros _. exact EA0.
          - cbn [snd]. rewrite GM1. exact RD. }
        exact (rhinvC_of_rdW40 m6 _ pv g1 GRH6 GRW6 GCP6 SZ1 EA1).
      - intros MW. exfalso. rewrite GM1, RD in MW. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in MW. lia. }
    pose proof (f_equal d_t ZX) as DTA. pose proof (f_equal d_arena ZX) as DAA. pose proof (f_equal d_h ZX) as DHX.
    pose proof (f_equal d_out_bytes ZX) as OBX. pose proof (f_equal d_pc ZX) as PCX. pose proof (f_equal d_fe ZX) as FEX.
    pose proof (f_equal d_steps ZX) as DSX.
    cbn in DTA, DAA, DHX, OBX, PCX, FEX, DSX.
    assert (ZT7 : ZtInvU.ztinv d7).
    { pose proof (LR_ZTINV _ _ _ _ _ LRc) as Z5.
       
      assert (EAx : GzRdErrno.erange (zt_errno (d_t d6))).
      { rewrite XERR.
        exact (GzRdErrno.gzfread_errno ZHooksD.G0 GzReadM.GZ_RD_FUEL GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                 GzReadM.GZ_RD_FUEL szv niv g (ZHooksS.gs0 d5) (r1, bytes1, g1) gs1
                 ltac:(first [exact ZTE5 | (cbn [ZHooksS.gs_errno ZHooksS.gs0]; exact ZTE5)]) RR1). }
      pose proof (ztinv_t40U d5 (zt_sys (d_t d6)) (zt_errno (d_t d6)) Z5 EAx) as Z5t.
      apply (HStoreKitSU.ztinv_refile37U _ d7 slot HE6 Z5t).
      - unfold d7. cbn [d_t sd_h sd_t]. exact DTA.
      - unfold d7, HS6. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
      - intros z ds H. discriminate H.
      - intros z st0 H. discriminate H.
      - intros g0 Hp. unfold HE6 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
        rewrite GM1.
        pose proof Z5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
        destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right]; (split; [exact MM | exact NN]). }
    assert (LR7 : librep m6 d7 (pws c5) LAc LBL6).
    { refine (LR_REFILE_GZ m5 m6 d5 d7 (pws c5) LAc LBLc LBL6 slot g g1 (zt_sys (d_t d6)) (zt_errno (d_t d6)) Fr nb NL
                LRc SL _ _ _ _ INC DB ELBL LRNL ND5 NDB6 _ ZT7 HINV7 M2 M3).
      - exact HPGc.
      - unfold d7, HS6. cbn [d_h sd_h]. rewrite DHX, EN5. reflexivity.
      - unfold d7. cbn [d_t sd_h]. exact DTA.
      - unfold d7. cbn [d_arena sd_h]. exact DAA.
      - unfold d7, HS6. cbn [d_h d_blocks sd_h]. rewrite DHX.
        unfold ZliftSRefileP.gz_refile_h in PERM6. rewrite EN5 in PERM6. exact PERM6. }
     
    pose proof NL6 as (V6 & REL6 & WF6 & _).
    pose proof WF6 as WF60. destruct WF60 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL6 WH6 _ _ _ _].
    assert (EIN6 : In e (d_h d6)) by (rewrite DHX; exact EIN).
    assert (HSR6 : hs_rel hp (d_h d6) (mv_h c5)).
    { pose proof REL6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & _ & _ & H & _). exact H. }
    assert (HSR7 : hs_rel hp HS6 (mv_h c5)).
    { unfold HS6. rewrite set_nthN_set_nth. apply (HStoreKitSU.hs_rel_set_nth37U hp _ _ _ HE6 h_empty HSR6).
      intros [[k p0] n0] HR. rewrite <- nthN_nth, DHX, EN5 in HR. unfold HE6. cbn in HR |- *.
      destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ5.
      split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ5 Hp; lia|]. split; [exact Hp | exact Hn]. }
    assert (WF7 : vm_wf (sd_h d6 HS6)).
    { apply HStoreKitSU.vm_wf_sd_h37U; [exact WF6 | unfold HS6; rewrite length_set_nthN; exact WHL6 |].
      unfold HS6. rewrite set_nthN_set_nth.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact WH6 |].
      pose proof (proj1 (Forall_forall _ _) WH6 e EIN6) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE6.
      cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
     
    assert (GR7 : forall i g0, (i < 16)%N -> h_p (nthN i HS6 h_empty) = Some (ZO_gz g0) ->
                    GzBoundS.gz_runU (d_steps (sd_h d6 HS6)) g0).
    { assert (ST7 : d_steps (sd_h d6 HS6) = d_steps d5) by (change (d_steps (sd_h d6 HS6)) with (d_steps d6); exact DSX).
      rewrite ST7. unfold HS6. rewrite DHX.
      apply (runU_set40 (d_h d5) slot HE6 (d_steps d5) (vw_h_len _ WFc) SL GZBc).
      intros g0 Hp. unfold HE6 in Hp. cbn [h_p] in Hp. injection Hp as <-.
      assert (SPRE : GzRdStepS.rd_spre g (ZHooksS.gs0 d5))
        by exact (conj (conj RH MSGOK) (conj RDW (conj CP0 (conj BND (conj SW5 F2))))).
      destruct (GzRdStepPf.gzfread_rstep g (ZHooksS.gs0 d5) szv niv GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
                  (r1, bytes1, g1) gs1 SPRE (Nat.le_refl _) (Nat.le_refl _) SZ0 NI0 LENB RR1) as (LOW1 & SUM1).
      rewrite DS5. replace (d_steps d) with (d_steps d - 1 + 1) by (clear - GS1; lia).
      exact (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g1 ltac:(clear - GS1; lia) (GSR slot g SL HPGd) LOW1 SUM1). }
    pose proof (HStoreKitSU.minvnl_hstore37U hp F d6 HS6 st6 m6 m6 c5 LAc LBL6 _ [] AOK NL6 (munch_refl [] m6)
                  (wmono_refl psegsUS m6) MI6 (Forall_nil _) (HStoreKitSU.vm_rel_sd_h37U _ _ _ _ _ _ REL6 HSR7) WF7 GR7)
      as NL7.
    change (sd_h d6 HS6) with d7 in NL7.
     
    assert (SV6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply DrvAgree.rw_cells_magree; [exact MAG6 | exact SV5 |]. intros a Ha. cbv beta. clear - Ha.
      unfold SU_DS_SAVES_OFF in *. lia. }
    assert (LOC6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply DrvAgree.rw_cells_magree; [exact MAG6 | exact LOC5 |]. intros a Ha. cbv beta. clear - Ha. lia. }
    assert (PRA6 : presSU F (winArmSU F) m m6) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA5 | exact PRA56]).
    assert (PC5 : d_pc d5 <= d_fe d5)
      by (pose proof (mf_pc _ _ _ M5) as Q1; pose proof (mf_fe _ _ _ M5) as Q2; first [ (clear - Q1 Q2; lia) | lia ]).
    assert (ALB : d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + 9) by (rewrite TKE; clear - NTB; lia).
    assert (MFA7 : mf 9 d5 d7) by (unfold d7; apply mf_zexit_h40; [exact ZX | exact ALB | clear; lia | exact PC5]).
    assert (MF7 : mf 9 d d7).
    { change (mf 9 d d7) with (mf (0 + 9) d d7). eapply mf_trans; [exact M5 | exact MFA7 | clear; lia | clear; lia]. }
    assert (OB7 : d_out_bytes d7 = d_out_bytes d) by (unfold d7; cbn [d_out_bytes sd_h]; rewrite OBX; exact DO5).
    assert (PC7 : d_pc d7 <= d_fe d7) by (unfold d7; cbn [d_pc d_fe sd_h]; rewrite PCX, FEX; exact PC5).
    assert (RLE : r1 <= 32768).
    { destruct (Z.eq_dec szv 0) as [Z0|Z0]; [rewrite (RZ0 Z0); clear; lia|].
      assert (RS1 : r1 <= r1 * szv) by (clear - R0 SZ0 Z0; nia). clear - RS1 RSZ LEN6 FLR. lia. }
    assert (OVR : ovb = true -> r1 = 0).
    { intros OT. pose proof (FLZ OT) as F0. assert (SP0 : 0 < szv) by (unfold szv; rewrite OT; cbv iota; clear; lia).
      assert (RS0 : r1 * szv <= 0) by (clear - RSZ LEN6 F0; lia). clear - R0 SP0 RS0. nia. }
    assert (FIN : negb ovb && (0 <? r1) = true ->
              0 <= r1 * szv <= 32768 /\ r1 * szv <= Z.of_nat (length bytes1) /\ Forall (fun b => 0 <= b < 256) bytes1
              /\ u8ro psegsUS m6 SU_SC_IO (F_fmt_fp_lib.zb (firstn (Z.to_nat (r1 * szv)) bytes1))).
    { intros _. assert (RS : 0 <= r1 * szv) by (clear - R0 SZ0; nia).
      split; [split; [exact RS | clear - RSZ LEN6 FLR; lia]|].
      split; [exact RSZ|].
      split; [exact (fread_bytes40 g (ZHooksS.gs0 d5) szv niv r1 bytes1 g1 gs1 _ _ _ ENT (GzBytesS.gz_ranges_bytes g GRG) RH SW5 RR1)|].
      change SU_SC_IO with S40_SCIO.
      apply u8ro_of_buf40U; [exact BB6 | clear - RS RSZ; lia]. }
     
    cbv beta iota. unfold ZArmsGen.hstore. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
     
    match goal with |- implM _ _ ?S ?Q ?MS => change (implM psegsUS (tail40U ovb szv niv r1 bytes1 g1 d7) S Q MS) end.
    rewrite (ret_pc_even S40_RET_GZFR) by (clear; unfold S40_RET_GZFR; cbn; lia).
    refine (a40U_tail F d m sv loc d7 st6 m6 c5 LAc LBL6 pv g1 r1 bytes1 ovb cz szv niv
              (if ovb then 0 else clamp40U (u mod 4097) cz) 9
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              AOK ROOM LSV NL7 LR7 GREP6 P0 (proj2 PTR) SV6 LOC6 PRA6 MF7 ltac:(clear; lia) PC7 OB7 FC6
              ltac:(clear - R0 RLE; lia) OVR CR eq_refl NIR ltac:(unfold niv; destruct ovb; reflexivity) FIN).
  Qed.

  Lemma su40_write :
    forall (F : actxSU),
    forall (d : DS),
    forall (st : PState),
    forall (ra : word),
    forall (t0 : word),
    forall (t1 : word),
    forall (t2 : word),
    forall (a0 : word),
    forall (a1 : word),
    forall (a2 : word),
    forall (a3 : word),
    forall (a4 : word),
    forall (a5 : word),
    forall (a6 : word),
    forall (a7 : word),
    forall (s2 : word),
    forall (s3 : word),
    forall (s4 : word),
    forall (s5 : word),
    forall (s6 : word),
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
    forall (AOK : suactx_ok F),
    forall (c : vmc),
    forall (MC : MemInvSUc librep hp F d st m c),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NB0 : d_nbits d = 0),
    forall (LSV : length sv = 13%nat),
    forall (SV : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)),
    forall (LOC : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 248 loc]),
    forall (FRM : frm0 fc),
    forall (FSZall : (28 <= 40)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX ∧ SysAbsentOk.sys_absent_ok (zt_sys (d_t d))),
    forall (GR : gz_roomSU d),
    forall (XK : ExitKitUS.exit_kitSU m),
    forall (FSZ : (28 <= 40)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (ALO : ATOP <= ac_lo F),
    forall (ARS : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME),
    forall (ATR : ac_sp F + SU_TR_FRAME <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (PKC : pk_cfg (ac_k F) = ac_cfg F),
    forall (slot : N),
    forall (e : handle zobj),
    forall (y1 : word),
    forall (y11 : word),
    forall (y12 : word),
    forall (y13 : word),
    forall (y14 : word),
    forall (y15 : word),
    forall (m2 : mem),
    let d2 : DS := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in
    let c2 : vmc := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in
    forall (MC2 : MemInvSUc librep hp F d2 st m2 c2),
    let pv : Z := nthN slot (pws c) 0 in
    forall (A0R : 0 <= pv < 2 ^ 64),
    forall (SL : (slot < 16)%N),
    forall (EE : e = nthN slot (d_h d) h_empty),
    forall (HK : h_kind e = K_GZ),
    forall (HPN : h_p e ≠ None),
    forall (HPA : hp (h_p e) pv),
    forall (P0 : 0 < pv),
    forall (MU2 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m2),
    forall (WM2 : wmono psegsUS m m2),
    forall (PR2 : presSU F (winVSU F) m m2),
    forall (MF2 : mf 0 d d2),
    forall (DI2 : dinv d2),
    forall (LA2 : list block),
    forall (LBL2 : list block),
    forall (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) c2),
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : vm_wf d2),
    forall (CH2 : arena_chain psegsUS m2 (mv_arena c2) (d_arena d2) LA2),
    forall (SCR2 : scratch_ok m2 d2 LA2),
    forall (HP2 : RHEAP st (ac_lb F ++ LA2 ++ LBL2) m2),
    forall (CB2 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
    forall (LR2 : librep m2 d2 (pws c2) LA2 LBL2),
    forall (AEF2 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m2 d2),
    forall (SO2 : stdout_file m2 (ps_so st)),
    let P2 : list byte := to_bytes (d_prog d2) in
    forall (PAY2 : bytes_at psegsUS m2 (ac_pay F) P2),
    forall (CFG2 : bytes_at psegsUS m2 (ac_cfg F) (to_bytes (d_cfg d2))),
    forall (IB12 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR2 : rw_cells psegsUS m2 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d2)))]),
    forall (UP2 : stdout_ptr_cells m2),
    forall (UR2 : prelro_cells0 m2),
    forall (SYS2 : TrampSysStmtSU.sys_cells m2 (zt_sys (d_t d2))),
    forall (SB2 : sbufs_cellsSU m2),
    forall (MEMI2 : mem_inv psegsUS m2),
    forall (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F)),
    forall (AUX2 : rauxv_ok m2 (ac_ab F)),
    forall (G232 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d2) g),
    forall (WFC2 : vmc_wf c2),
    forall (PRE2 : u8_pre (ac_sp F + SU_V_OFF) c2 P2),
    forall (PPOS2 : 0 < ac_pay F),
    forall (PTOP2 : ac_pay F + zlength (d_prog d2) <= ATOP),
    forall (E21 : mv_prog c2 = ac_pay F),
    forall (E22 : mv_prog_len c2 = zlength (d_prog d2)),
    forall (E23 : mv_pc c2 = d_pc d2),
    forall (E24 : mv_op_off c2 = d_op_off d2),
    forall (E25 : mv_frame_end c2 = d_fe d2),
    forall (PB2 : u8ro psegsUS m2 (mv_prog c2) P2),
    let b : Z := (A26D.u8D d2).1 in
    forall (UB3 : b = u8_val c2 (to_bytes (d_prog d2))),
    let d3 : DS := (A26D.u8D d2).2 in
    let c3 : vmc := set_pc c2 (u8_pc c2) in
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3 : vm_wf d3),
    forall (K3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d2 d3),
    forall (CH3 : A26D.choiceD 17 d2 = ((Z.to_N b mod 17)%N, d3)),
    forall (y81 : word),
    forall (y82 : word),
    forall (y83 : word),
    forall (m3 : mem),
    forall (MU3 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m2 m3),
    forall (WM3 : wmono psegsUS m2 m3),
    forall (MI3 : mem_inv psegsUS m3),
    forall (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3),
    forall (PB3 : u8ro psegsUS m3 (mv_prog c2) P2),
    forall (BR : 0 <= b < 256),
    forall (PC2 : d_pc d2 <= d_fe d2),
    forall (PS3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d2 d3),
    forall (MF3 : mf 0 d2 d3),
    forall (DI3 : dinv d3),
    forall (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)),
    forall (DST3 : d_steps d3 = d_steps d2),
    forall (KP3 : d_prog d3 = d_prog d2),
    forall (KC3 : d_cfg d3 = d_cfg d2),
    forall (KFE3 : d_fe d3 = d_fe d2),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KA3 : d_arena d3 = d_arena d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KS3 : d_sched32 d3 = d_sched32 d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (KOB3 : d_out_bytes d3 = d_out_bytes d2),
    forall (KOW3 : d_out_written d3 = d_out_written d2),
    forall (KDG3 : d_digest d3 = d_digest d2),
    forall (KTE3 : d_terse d3 = d_terse d2),
    forall (MC3 : MemInvSUc librep hp F d3 st m3 c3),
    forall (LA3 : list block),
    forall (LBL3 : list block),
    forall (NL3 : MemInvSUcNL hp F d3 st m3 c3 LA3 LBL3 (Z_to_bv 64 (zt_errno (d_t d3)))),
    forall (LR3 : librep m3 d3 (pws c3) LA3 LBL3),
    forall (m4 : mem),
    forall (z1 : word),
    forall (z11 : word),
    forall (z12 : word),
    forall (z13 : word),
    forall (z14 : word),
    forall (z15 : word),
    let u : Z := (A26D.u16D d3).1 in
    forall (U16R : 0 <= u < 65536),
    let d4 : DS := (A26D.u16D d3).2 in
    let c4 : vmc := set_pc c3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c3 (to_bytes (d_prog d3))) in
    forall (NL4 : MemInvSUcNL hp F d4 st m4 c4 LA3 LBL3 (Z_to_bv 64 (zt_errno (d_t d4)))),
    forall (LR4 : librep m4 d4 (pws c3) LA3 LBL3),
    forall (DK4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d3 d4),
    forall (PS4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d3 d4),
    forall (MU4 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m3 m4),
    forall (WM4 : wmono psegsUS m3 m4),
    forall (PC3 : d_pc d3 <= d_fe d3),
    forall (MF4 : mf 0 d3 d4),
    forall (DI4 : dinv d4),
    forall (MC4 : MemInvSUc librep hp F d4 st m4 c4),
    forall (DST4 : d_steps d4 = d_steps d3),
    forall (KP4 : d_prog d4 = d_prog d3),
    forall (KC4 : d_cfg d4 = d_cfg d3),
    forall (KFE4 : d_fe d4 = d_fe d3),
    forall (KH4 : d_h d4 = d_h d3),
    forall (KT4 : d_t d4 = d_t d3),
    forall (KA4 : d_arena d4 = d_arena d3),
    forall (KB4 : d_blocks d4 = d_blocks d3),
    forall (KS4 : d_sched32 d4 = d_sched32 d3),
    forall (KN4 : d_alloc_n d4 = d_alloc_n d3),
    forall (KOB4 : d_out_bytes d4 = d_out_bytes d3),
    forall (KOW4 : d_out_written d4 = d_out_written d3),
    forall (KDG4 : d_digest d4 = d_digest d3),
    forall (KTE4 : d_terse d4 = d_terse d3),
    forall (LA4 : list block),
    forall (LBL4 : list block),
    forall (V4m : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c4),
    forall (REL4m : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (WF4m : vm_wf d4),
    forall (CH4m : arena_chain psegsUS m4 (mv_arena c4) (d_arena d4) LA4),
    forall (SCR4 : scratch_ok m4 d4 LA4),
    forall (HP4 : RHEAP st (ac_lb F ++ LA4 ++ LBL4) m4),
    forall (CB4 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
    forall (LR4m : librep m4 d4 (pws c4) LA4 LBL4),
    forall (AEF4 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 d4),
    forall (SO4 : stdout_file m4 (ps_so st)),
    let P4 : list byte := to_bytes (d_prog d4) in
    forall (PAY4 : bytes_at psegsUS m4 (ac_pay F) P4),
    forall (CFG4 : bytes_at psegsUS m4 (ac_cfg F) (to_bytes (d_cfg d4))),
    forall (IB14 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + zlength (d_cfg d4) <= ac_pay F),
    forall (IB34 : ac_pay F + zlength (d_prog d4) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR4 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d4)))]),
    forall (UP4 : stdout_ptr_cells m4),
    forall (UR4 : prelro_cells0 m4),
    forall (SYS4 : TrampSysStmtSU.sys_cells m4 (zt_sys (d_t d4))),
    forall (SB4 : sbufs_cellsSU m4),
    forall (MEMI4 : mem_inv psegsUS m4),
    forall (ST4m : stk psegsUS m4 (ac_lo F) (ac_sp F)),
    forall (AUX4 : rauxv_ok m4 (ac_ab F)),
    forall (G234 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d4) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d4) g),
    forall (WFC4 : vmc_wf c4),
    forall (PRE4 : u8_pre (ac_sp F + SU_V_OFF) c4 P4),
    forall (PPOS4 : 0 < ac_pay F),
    forall (PTOP4 : ac_pay F + zlength (d_prog d4) <= ATOP),
    forall (E41 : mv_prog c4 = ac_pay F),
    forall (E42 : mv_prog_len c4 = zlength (d_prog d4)),
    forall (E43 : mv_pc c4 = d_pc d4),
    forall (E44 : mv_op_off c4 = d_op_off d4),
    forall (E45 : mv_frame_end c4 = d_fe d4),
    forall (EB4 : mv_bits c4 = d_bits d4),
    forall (ENB4 : mv_nbits c4 = d_nbits d4),
    forall (PB4' : u8ro psegsUS m4 (mv_prog c4) P4),
    forall (FOK4 : dsl_flag_spec_r2.flag_ok c4),
    forall (STlo4 : stk psegsUS m4 (ac_lo F) (ac_sp F - SU_DS_FRAME)),
    forall (SThi4 : stk psegsUS m4 (ac_sp F - SU_DS_FRAME) (ac_sp F)),
    let wb : bool := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d4).1 in
    forall (ovb : bool),
    forall (OVE : ovb = wb),
    forall (FV : Z.b2z ovb = dsl_flag_spec_r2.flag_val c4 (to_bytes (d_prog d4))),
    let d5 : DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d4).2 in
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 (dsl_flag_spec_r2.flag_vmc c4 (to_bytes (d_prog d4)))),
    forall (WF5 : vm_wf d5),
    forall (DK5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d4 d5),
    forall (MF5 : mf 0 d4 d5),
    forall (DI5 : dinv d5),
    forall (y51 : word),
    forall (y511 : word),
    forall (y512 : word),
    forall (y513 : word),
    forall (m5 : mem),
    forall (MU5 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F + SU_V_OFF + 576, ac_sp F + SU_V_OFF + 584); (ac_sp F - SU_DS_FRAME - 16, ac_sp F - SU_DS_FRAME)] m4 m5),
    forall (WM5 : wmono psegsUS m4 m5),
    forall (MI5 : mem_inv psegsUS m5),
    let c5 : vmc := dsl_flag_spec_r2.flag_vmc c4 P4 in
    forall (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c5),
    forall (PB5 : u8ro psegsUS m5 (mv_prog c4) P4),
    forall (STlo5 : stk psegsUS m5 (ac_lo F) (ac_sp F - SU_DS_FRAME)),
    forall (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)),
    forall (DST5 : d_steps d5 = d_steps d4),
    forall (KP : d_prog d5 = d_prog d4),
    forall (KC : d_cfg d5 = d_cfg d4),
    forall (KFE : d_fe d5 = d_fe d4),
    forall (KH : d_h d5 = d_h d4),
    forall (KT : d_t d5 = d_t d4),
    forall (KA : d_arena d5 = d_arena d4),
    forall (KB : d_blocks d5 = d_blocks d4),
    forall (KS : d_sched32 d5 = d_sched32 d4),
    forall (KN : d_alloc_n d5 = d_alloc_n d4),
    forall (KOB : d_out_bytes d5 = d_out_bytes d4),
    forall (KOW : d_out_written d5 = d_out_written d4),
    forall (KDG : d_digest d5 = d_digest d4),
    forall (KTE : d_terse d5 = d_terse d4),
    forall (MC5 : MemInvSUc librep hp F d5 st m5 c5),
    forall (SV5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)),
    forall (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc]),
    forall (PRA23 : presSU F (winArmSU F) m2 m3),
    forall (PRA34 : presSU F (winArmSU F) m3 m4),
    forall (PRA45 : presSU F (winArmSU F) m4 m5),
    forall (PRA5 : presSU F (winArmSU F) m m5),
    forall (M5 : mf 0 d d5),
    forall (MFA : arm_frame d d5),
    forall (NR : 0 <= u mod 4097 < 4097),
    forall (PVE : pv = nthN slot (pws c) 0),
    forall (DH2 : d_h d2 = d_h d),
    forall (DB2 : d_blocks d2 = d_blocks d),
    forall (DN2 : d_alloc_n d2 = d_alloc_n d),
    forall (DO2 : d_out_bytes d2 = d_out_bytes d),
    forall (DS2 : d_steps d2 = d_steps d),
    forall (DT2 : d_t d2 = d_t d),
    forall (DH5 : d_h d5 = d_h d),
    forall (DB5 : d_blocks d5 = d_blocks d),
    forall (DN5 : d_alloc_n d5 = d_alloc_n d),
    forall (DO5 : d_out_bytes d5 = d_out_bytes d),
    forall (DT5 : d_t d5 = d_t d),
    forall (DS5 : d_steps d5 = d_steps d),
    forall (MH5 : mv_h c5 = mv_h c),
    forall (PWS5 : pws c5 = pws c),
    forall (LAc : list block),
    forall (LBLc : list block),
    forall (MNLc : MemInvSUcNL hp F d5 st m5 c5 LAc LBLc (Z_to_bv 64 (zt_errno (d_t d5)))),
    forall (LRc : librep m5 d5 (pws c5) LAc LBLc),
    forall (Vc : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c5),
    forall (RELc : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WFc : vm_wf d5),
    forall (CHc : arena_chain psegsUS m5 (mv_arena c5) (d_arena d5) LAc),
    forall (SCRc : scratch_ok m5 d5 LAc),
    forall (HPc : RHEAP st (ac_lb F ++ LAc ++ LBLc) m5),
    forall (BRKc : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
    forall (AEFc : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m5 d5),
    forall (SOc : stdout_file m5 (ps_so st)),
    forall (PAYc : bytes_at psegsUS m5 (ac_pay F) (to_bytes (d_prog d5))),
    forall (CFGc : bytes_at psegsUS m5 (ac_cfg F) (to_bytes (d_cfg d5))),
    forall (B1c : blk_addr (ac_buf F) <= ac_cfg F),
    forall (B2c : ac_cfg F + zlength (d_cfg d5) <= ac_pay F),
    forall (B3c : ac_pay F + zlength (d_prog d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERRc : rw_cells psegsUS m5 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d5)))]),
    forall (SOPc : stdout_ptr_cells m5),
    forall (PREc : prelro_cells0 m5),
    forall (SYSc : TrampSysStmtSU.sys_cells m5 (zt_sys (d_t d5))),
    forall (SBc : sbufs_cellsSU m5),
    forall (MEMIc : mem_inv psegsUS m5),
    forall (STc : stk psegsUS m5 (ac_lo F) (ac_sp F)),
    forall (AUXc : rauxv_ok m5 (ac_ab F)),
    forall (GZBc : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d5) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d5) g),
    forall (KEc : ∀ e : handle zobj, In e (d_h d5) → (h_kind e = K_DEF ↔ ∃ (z : zstrm) (ds : deflate_state), h_p e = Some (ZO_def z ds)) ∧ (h_kind e = K_INF ↔ ∃ (z : zstrm) (st : inflate_state), h_p e = Some (ZO_inf z st)) ∧ (h_kind e = 0 → h_p e = None) ∧ (∃ pv : Z, hp (h_p e) pv ∧ 0 <= pv < 2 ^ 64) ∧ (h_kind e = K_RAW ↔ ∃ bs : list Z, h_p e = Some (ZO_raw bs)) ∧ (h_kind e = K_ZBUF ↔ ∃ bs : list Z, h_p e = Some (ZO_zbuf bs)) ∧ (h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g)) ∧ (h_kind e = K_FD ↔ ∃ fd : Z, h_p e = Some (ZO_fd fd))),
    forall (KGc : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d5) h_empty) = Some (ZO_gz g) → GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (d_blocks d5) LBLc) (nthN i (pws c5) 0) g),
    forall (EIN : In e (d_h d5)),
    forall (KGZ : h_kind e = K_GZ ↔ ∃ g : GzStateS.gzst, h_p e = Some (ZO_gz g)),
    forall (g : GzStateS.gzst),
    forall (HPG : h_p e = Some (ZO_gz g)),
    forall (HPGc : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_gz g)),
    forall (EN5 : nthN slot (d_h d5) h_empty = e),
    forall (HINVc : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (d_blocks d5) LBLc) pv g),
    forall (GRH : GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m5 (LibBlkMap.bmap (d_blocks d5) LBLc) pv g),
    forall (GRD : GzStateS.gz_mode g = GzStateS.GZ_READ → OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC m5 (LibBlkMap.bmap (d_blocks d5) LBLc) pv g),
    forall (GWR : GzStateS.gz_mode g = GzStateS.GZ_WRITE → GzStateS.gz_have g = 0 ∧ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m5 (LibBlkMap.bmap (d_blocks d5) LBLc) pv g),
    forall (pa0 : Z),
    forall (ma0 : Z),
    forall (ia0 : Z),
    forall (oa0 : Z),
    forall (nx0 : Z),
    forall (st00 : Z),
    forall (jk0 : Z),
    forall (hw0 : Z),
    forall (ef0 : Z),
    forall (rs0 : Z),
    forall (fn0 : Z),
    forall (ni00 : Z),
    forall (no00 : Z),
    forall (ao0 : Z),
    forall (pd10 : list byte),
    forall (pd20 : list byte),
    forall (zr10 : list byte),
    forall (zr20 : list byte),
    forall (k0 : block),
    forall (Hk0 : LibBlkMap.bmap (d_blocks d5) LBLc (GzStateS.gz_self g) = Some k0),
    forall (HA0 : blk_addr k0 = pv),
    forall (Hn0 : 248 <= blk_size k0),
    forall (K0F : In k0 (ac_lb F ++ LAc ++ LBLc)),
    forall (KR1 : 0 < blk_addr k0),
    forall (KR2 : blk_addr k0 mod 16 = 0),
    forall (KR3 : 0 <= blk_size k0),
    forall (KR4 : blk_addr k0 + blk_size k0 <= ATOP),
    forall (KR5 : blk_addr k0 + blk_size k0 <= AddrUS.img_lo ∨ AddrUS.img_hi <= blk_addr k0),
    forall (PVA : pv + 248 <= ATOP),
    forall (PTR : 0 < pv ∧ pv mod 8 = 0),
    let cz : Z := b mod 17 in
    forall (CR : 0 <= cz < 17),
    forall (w10 : word),
    forall (w11 : word),
    forall (w12 : word),
    forall (ESC : Z.of_N SC_IO = 32768),
    let szv : Z := if ovb then 4294967297 else cz in
    let niv : Z := if ovb then 4294967296 else clamp40U (u mod 4097) cz in
    forall (ECL : (if ovb then 4294967296 else if negb (szv =? 0) && (32768 <? szv * (u mod 4097)) then 32768 / szv else u mod 4097) = niv),
    forall (NIR : 0 <= niv < 2 ^ 64),
    forall (NRD : GzStateS.gz_mode g ≠ GzStateS.GZ_READ),
    implM psegsUS (bindD (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, GzReadFuel.rd_look StrError.strerror_m) (λ G : Type, GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL szv niv g)) (λ '(r, bytes, g'), bindD (ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e)) (λ _ : (), bindD (znote ps_so set_so_ps (s "gz_fread size=" ++ udecZ (if ovb then 0 else szv) ++ s " n=" ++ udecZ (if ovb then 0 else niv) ++ s " ov=" ++ sdecZ (if ovb then 1 else 0) ++ s " rc=" ++ udecZ r ++ s " err=" ++ sdecZ (GzRdArmsS.gz_errS g') ++ s " eof=" ++ sdecZ (GzRdArmsS.gz_eofS g') ++ [10])) (λ _ : (), bindD (if negb ovb && (0 <? r) then zreport ps_so set_so_ps (s "  data") 0 (firstn (Z.to_nat (r * szv)) bytes) else ret ()) (λ _ : (), ret (if (r =? 0) && (ovb || negb (szv =? 0) && negb (niv =? 0)) && negb (GzRdArmsS.gz_errS g' =? Z_OK) && negb (GzRdArmsS.gz_errS g' =? Z_BUF_ERROR) then DSL_LIBERR else DSL_OK))))) d5) st (arm_postSU librep hp F 40 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S40_RET_GZFR) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (if ovb then 0 else cz)) (Z_to_bv 64 S40_SCIO) (Z_to_bv 64 szv) (Z_to_bv 64 niv) (Z_to_bv 64 pv) z14 z15 a6 a7 (Z_to_bv 64 (Z.b2z ovb)) (Z_to_bv 64 pv) (Z_to_bv 64 (if ovb then 0 else clamp40U (u mod 4097) cz)) (Z_to_bv 64 szv) (Z_to_bv 64 niv) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrUS.f_gzfread) fc None m5 (seg_rom psegsUS)).
  Proof.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZall GR XK FSZ A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 d2 c2 MC2 pv A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 DI2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 P2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 G232 WFC2 PRE2 PPOS2 PTOP2 E21 E22 E23 E24 E25 PB2 b UB3 d3 c3 REL3 WF3 K3 CH3 y81 y82 y83 m3 MU3 WM3 MI3 V3 PB3 BR PC2 PS3 MF3 DI3 ST3 DST3 KP3 KC3 KFE3 KH3 KT3 KA3 KB3 KS3 KN3 KOB3 KOW3 KDG3 KTE3 MC3 LA3 LBL3 NL3 LR3 m4 z1 z11 z12 z13 z14 z15 u U16R d4 c4 NL4 LR4 DK4 PS4 MU4 WM4 PC3 MF4 DI4 MC4 DST4 KP4 KC4 KFE4 KH4 KT4 KA4 KB4 KS4 KN4 KOB4 KOW4 KDG4 KTE4 LA4 LBL4 V4m REL4m WF4m CH4m SCR4 HP4 CB4 LR4m AEF4 SO4 P4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4m AUX4 G234 WFC4 PRE4 PPOS4 PTOP4 E41 E42 E43 E44 E45 EB4 ENB4 PB4' FOK4 STlo4 SThi4 wb ovb OVE FV d5 REL5 WF5 DK5 MF5 DI5 y51 y511 y512 y513 m5 MU5 WM5 MI5 c5 V5 PB5 STlo5 ST5 DST5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC5 SV5 LOC5 PRA23 PRA34 PRA45 PRA5 M5 MFA NR PVE DH2 DB2 DN2 DO2 DS2 DT2 DH5 DB5 DN5 DO5 DT5 DS5 MH5 PWS5 LAc LBLc MNLc LRc Vc RELc WFc CHc SCRc HPc BRKc AEFc SOc PAYc CFGc B1c B2c B3c ERRc SOPc PREc SYSc SBc MEMIc STc AUXc GZBc KEc KGc EIN KGZ g HPG HPGc EN5 HINVc GRH GRD GWR pa0 ma0 ia0 oa0 nx0 st00 jk0 hw0 ef0 rs0 fn0 ni00 no00 ao0 pd10 pd20 zr10 zr20 k0 Hk0 HA0 Hn0 K0F KR1 KR2 KR3 KR4 KR5 PVA PTR cz CR w10 w11 w12 ESC szv niv ECL NIR NRD.
    assert (WMD : GzStateS.gz_mode g = GzStateS.GZ_WRITE) by (eapply GzRdOpsNrSU.nr_modeU; [exact GRH | exact NRD]).
    pose proof GRH as Hrep0. unfold GzReadP.rep, GzStateP.gzrep in Hrep0.
    destruct Hrep0 as (pa & ma2 & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
    match goal with |- implM _ (bindD ?LIFT ?K ?D) ?S ?Q ?MS =>
      eapply implMD_bind with (Q1 := fun p s' ms' => implM psegsUS (K (fst p) (snd p)) s' Q ms') end.
    2: { intros a d' s' ms' H. exact H. }
    apply (GzRdOpsNrSU.nr_implMU _ _ (0, [], g)).
    { unfold GzRdOpsM.gzfread_m. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ) eqn:E;
        [apply Z.eqb_eq in E; contradiction | reflexivity]. }
    destruct (stk_split _ _ _ (ac_sp F - SU_DS_FRAME) _ ST5 ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STa5 STb5].
    eapply GzRdOpsNrSU.gzfread_nr_machineU with (m := m5) (q := ac_sp F - SU_DS_FRAME) (lo := ac_lo F) (p := pv) (g := g)
      (pa := pa) (ma := ma2) (ia := ia) (oa := oa) (nx := nx) (st0 := st0) (jk := jk) (hw := hw) (ef := ef) (rs := rs)
      (fn := fn) (ni := ni) (no := no) (ao := ao) (pad1 := pad1) (pad2 := pad2) (zr1 := zr1) (zr2 := zr2);
      [ apply unsigned_lit; pose proof (@ATOP_hi rc) as AH0; unfold ATOP_MAX in AH0; clear - P0 PVA AH0; lia
      | unfold GzHandleSU.gz_ptrU; exact PTR
      | exact WMD | exact Hc | exact L1 | exact L2 | exact L3 | exact L4
      | exact STa5
      | clear - ARS; unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
      | pose proof (@ATOP_lo rc) as AL0; clear - ALO ARS ATR AB47 AL0; unfold ATOP_MIN, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
      | clear - PVA ALO; lia
      | exact MI5
      | ].
    intros m6 a0' a4' a5' MU6 WM6 MI6 ST6 Hc6 ->.
    cbv beta. cbn [fst snd].
    unfold ZArmsGen.hstore. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
     
    assert (HEe : {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := h_n e |} = e)
      by (destruct e as [ek ep en]; cbn in HK, HPG |- *; subst; reflexivity).
    rewrite HEe.
    assert (SNE : set_nthN slot (d_h d5) e = d_h d5).
    { rewrite set_nthN_set_nth. rewrite <- EN5 at 1. rewrite nthN_nth. apply set_nth_self40.
      pose proof (vw_h_len _ WFc) as HL. first [ (clear - HL SL; lia) | lia ]. }
    rewrite SNE, sd_h_self40.
     
    assert (ST6' : stk psegsUS m6 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact ST6| eapply stk_transport_disjoint; [exact STb5| exact MU6| exact WM6| cbn; lia]
        | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
    assert (V6 : VAT psegsUS m6 (ac_sp F + SU_V_OFF) c5).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact Vc| exact MU6| exact WM6|].
      cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME in *. split; [lia| exact I]. }
    assert (MC6 : MemInvSUc librep hp F d5 st m6 c5).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d5 d5 st m5 m6 _ c5 c5 AOK MC5 MU6 WM6);
        first [ exact MI6 | exact ST6' | exact V6 | exact RELc | exact WFc | reflexivity | apply Z.le_refl
              | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *;
                 clear - ALO ARS ATR AB47; lia)
              | (match goal with |- ?G => idtac "MC6_LEFT" G end; fail 1) ]. }
    destruct (proj1 (MemInvSUc_NL librep hp F d5 st m6 c5) MC6) as (LA6 & LBL6 & NL6 & LR6).
    destruct (LR_KINDS m6 d5 (pws c5) LA6 LBL6 LR6) as (_ & KG6 & _).
    pose proof (KG6 slot g SL HPGc) as (GR6 & _ & _). rewrite PWS5, <- PVE in GR6.
    assert (SV6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_40 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [exact SV5| exact MU6| exact WM6
        | rewrite CS; cbn [disjoint_from]; unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia]. }
    assert (LOC6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [exact LOC5| exact MU6| exact WM6
        | cbn [cells_size csize disjoint_from]; unfold SU_DS_FRAME in *; lia]. }
    assert (PRA6 : presSU F (winArmSU F) m m6).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA5|].
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.presSU_arm F st LAc LBLc m5 m6 _ []); [exact HPc| exact AOK| exact MU6| exact WM6| | intros iv []].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_nil. }
    assert (PC5 : d_pc d5 <= d_fe d5)
      by (pose proof (mf_pc _ _ _ M5) as Q1; pose proof (mf_fe _ _ _ M5) as Q2; first [ (clear - Q1 Q2; lia) | lia ]).
     
    match goal with |- implM _ _ ?S ?Q ?MS => change (implM psegsUS (tail40U ovb szv niv 0 [] g d5) S Q MS) end.
    rewrite (ret_pc_even S40_RET_GZFR) by (clear; unfold S40_RET_GZFR; cbn; lia).
    refine (a40U_tail F d m sv loc d5 st m6 c5 LA6 LBL6 pv g 0 [] ovb cz szv niv
              (if ovb then 0 else clamp40U (u mod 4097) cz) 0
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              AOK ROOM LSV NL6 LR6 GR6 P0 (proj2 PTR) SV6 LOC6 PRA6 M5 ltac:(split; intro HZ; discriminate HZ) PC5 DO5 FRM
              ltac:(split; [intro HZ; discriminate HZ| reflexivity])
              (fun _ => eq_refl) CR eq_refl NIR ltac:(unfold niv; destruct ovb; reflexivity)
              ltac:(intros HN; exfalso; rewrite andb_false_r in HN; discriminate HN)).
  Qed.

  Lemma su40_found :
    forall (F : actxSU),
    forall (d : DS),
    forall (st : PState),
    forall (ra : word),
    forall (t0 : word),
    forall (t1 : word),
    forall (t2 : word),
    forall (a0 : word),
    forall (a1 : word),
    forall (a2 : word),
    forall (a3 : word),
    forall (a4 : word),
    forall (a5 : word),
    forall (a6 : word),
    forall (a7 : word),
    forall (s2 : word),
    forall (s3 : word),
    forall (s4 : word),
    forall (s5 : word),
    forall (s6 : word),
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
    forall (AOK : suactx_ok F),
    forall (c : vmc),
    forall (MC : MemInvSUc librep hp F d st m c),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NB0 : d_nbits d = 0),
    forall (LSV : length sv = 13%nat),
    forall (SV : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)),
    forall (LOC : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 248 loc]),
    forall (FRM : frm0 fc),
    forall (FSZall : (28 <= 40)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX ∧ SysAbsentOk.sys_absent_ok (zt_sys (d_t d))),
    forall (GR : gz_roomSU d),
    forall (XK : ExitKitUS.exit_kitSU m),
    forall (FSZ : (28 <= 40)%N → SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (ALO : ATOP <= ac_lo F),
    forall (ARS : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME),
    forall (ATR : ac_sp F + SU_TR_FRAME <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (PKC : pk_cfg (ac_k F) = ac_cfg F),
    forall (slot : N),
    forall (e : handle zobj),
    forall (y1 : word),
    forall (y11 : word),
    forall (y12 : word),
    forall (y13 : word),
    forall (y14 : word),
    forall (y15 : word),
    forall (m2 : mem),
    let d2 : DS := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in
    let c2 : vmc := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in
    forall (MC2 : MemInvSUc librep hp F d2 st m2 c2),
    let pv : Z := nthN slot (pws c) 0 in
    forall (A0R : 0 <= pv < 2 ^ 64),
    forall (FOUND : (slot < 16)%N ∧ e = nthN slot (d_h d) h_empty ∧ h_kind e = K_GZ ∧ h_p e ≠ None ∧ hp (h_p e) (nthN slot (pws c) 0) ∧ 0 < nthN slot (pws c) 0),
    forall (MU2 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m2),
    forall (WM2 : wmono psegsUS m m2),
    forall (PR2 : presSU F (winVSU F) m m2),
    forall (MF2 : mf 0 d d2),
    forall (DI2 : dinv d2),
    forall (LA2 : list block),
    forall (LBL2 : list block),
    forall (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) c2),
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : vm_wf d2),
    forall (CH2 : arena_chain psegsUS m2 (mv_arena c2) (d_arena d2) LA2),
    forall (SCR2 : scratch_ok m2 d2 LA2),
    forall (HP2 : RHEAP st (ac_lb F ++ LA2 ++ LBL2) m2),
    forall (CB2 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
    forall (LR2 : librep m2 d2 (pws c2) LA2 LBL2),
    forall (AEF2 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m2 d2),
    forall (SO2 : stdout_file m2 (ps_so st)),
    let P2 : list byte := to_bytes (d_prog d2) in
    forall (PAY2 : bytes_at psegsUS m2 (ac_pay F) P2),
    forall (CFG2 : bytes_at psegsUS m2 (ac_cfg F) (to_bytes (d_cfg d2))),
    forall (IB12 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR2 : rw_cells psegsUS m2 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d2)))]),
    forall (UP2 : stdout_ptr_cells m2),
    forall (UR2 : prelro_cells0 m2),
    forall (SYS2 : TrampSysStmtSU.sys_cells m2 (zt_sys (d_t d2))),
    forall (SB2 : sbufs_cellsSU m2),
    forall (MEMI2 : mem_inv psegsUS m2),
    forall (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F)),
    forall (AUX2 : rauxv_ok m2 (ac_ab F)),
    forall (G232 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d2) g),
    forall (WFC2 : vmc_wf c2),
    forall (PRE2 : u8_pre (ac_sp F + SU_V_OFF) c2 P2),
    forall (PPOS2 : 0 < ac_pay F),
    forall (PTOP2 : ac_pay F + zlength (d_prog d2) <= ATOP),
    forall (E21 : mv_prog c2 = ac_pay F),
    forall (E22 : mv_prog_len c2 = zlength (d_prog d2)),
    forall (E23 : mv_pc c2 = d_pc d2),
    forall (E24 : mv_op_off c2 = d_op_off d2),
    forall (E25 : mv_frame_end c2 = d_fe d2),
    forall (PB2 : u8ro psegsUS m2 (mv_prog c2) P2),
    let b : Z := (A26D.u8D d2).1 in
    forall (UB3 : b = u8_val c2 (to_bytes (d_prog d2))),
    let d3 : DS := (A26D.u8D d2).2 in
    let c3 : vmc := set_pc c2 (u8_pc c2) in
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3 : vm_wf d3),
    forall (K3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d2 d3),
    forall (CH3 : A26D.choiceD 17 d2 = ((Z.to_N b mod 17)%N, d3)),
    forall (y81 : word),
    forall (y82 : word),
    forall (y83 : word),
    forall (m3 : mem),
    forall (MU3 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m2 m3),
    forall (WM3 : wmono psegsUS m2 m3),
    forall (MI3 : mem_inv psegsUS m3),
    forall (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3),
    forall (PB3 : u8ro psegsUS m3 (mv_prog c2) P2),
    forall (BR : 0 <= b < 256),
    forall (PC2 : d_pc d2 <= d_fe d2),
    forall (PS3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d2 d3),
    forall (MF3 : mf 0 d2 d3),
    forall (DI3 : dinv d3),
    forall (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)),
    forall (DST3 : d_steps d3 = d_steps d2),
    forall (KP3 : d_prog d3 = d_prog d2),
    forall (KC3 : d_cfg d3 = d_cfg d2),
    forall (KFE3 : d_fe d3 = d_fe d2),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KA3 : d_arena d3 = d_arena d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KS3 : d_sched32 d3 = d_sched32 d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (KOB3 : d_out_bytes d3 = d_out_bytes d2),
    forall (KOW3 : d_out_written d3 = d_out_written d2),
    forall (KDG3 : d_digest d3 = d_digest d2),
    forall (KTE3 : d_terse d3 = d_terse d2),
    forall (MC3 : MemInvSUc librep hp F d3 st m3 c3),
    forall (LA3 : list block),
    forall (LBL3 : list block),
    forall (NL3 : MemInvSUcNL hp F d3 st m3 c3 LA3 LBL3 (Z_to_bv 64 (zt_errno (d_t d3)))),
    forall (LR3 : librep m3 d3 (pws c3) LA3 LBL3),
    forall (m4 : mem),
    forall (z1 : word),
    forall (z11 : word),
    forall (z12 : word),
    forall (z13 : word),
    forall (z14 : word),
    forall (z15 : word),
    let u : Z := (A26D.u16D d3).1 in
    forall (U16R : 0 <= u < 65536),
    let d4 : DS := (A26D.u16D d3).2 in
    let c4 : vmc := set_pc c3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c3 (to_bytes (d_prog d3))) in
    forall (NL4 : MemInvSUcNL hp F d4 st m4 c4 LA3 LBL3 (Z_to_bv 64 (zt_errno (d_t d4)))),
    forall (LR4 : librep m4 d4 (pws c3) LA3 LBL3),
    forall (DK4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d3 d4),
    forall (PS4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d3 d4),
    forall (MU4 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m3 m4),
    forall (WM4 : wmono psegsUS m3 m4),
    forall (PC3 : d_pc d3 <= d_fe d3),
    forall (MF4 : mf 0 d3 d4),
    forall (DI4 : dinv d4),
    forall (MC4 : MemInvSUc librep hp F d4 st m4 c4),
    forall (DST4 : d_steps d4 = d_steps d3),
    forall (KP4 : d_prog d4 = d_prog d3),
    forall (KC4 : d_cfg d4 = d_cfg d3),
    forall (KFE4 : d_fe d4 = d_fe d3),
    forall (KH4 : d_h d4 = d_h d3),
    forall (KT4 : d_t d4 = d_t d3),
    forall (KA4 : d_arena d4 = d_arena d3),
    forall (KB4 : d_blocks d4 = d_blocks d3),
    forall (KS4 : d_sched32 d4 = d_sched32 d3),
    forall (KN4 : d_alloc_n d4 = d_alloc_n d3),
    forall (KOB4 : d_out_bytes d4 = d_out_bytes d3),
    forall (KOW4 : d_out_written d4 = d_out_written d3),
    forall (KDG4 : d_digest d4 = d_digest d3),
    forall (KTE4 : d_terse d4 = d_terse d3),
    forall (LA4 : list block),
    forall (LBL4 : list block),
    forall (V4m : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c4),
    forall (REL4m : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (WF4m : vm_wf d4),
    forall (CH4m : arena_chain psegsUS m4 (mv_arena c4) (d_arena d4) LA4),
    forall (SCR4 : scratch_ok m4 d4 LA4),
    forall (HP4 : RHEAP st (ac_lb F ++ LA4 ++ LBL4) m4),
    forall (CB4 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
    forall (LR4m : librep m4 d4 (pws c4) LA4 LBL4),
    forall (AEF4 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 d4),
    forall (SO4 : stdout_file m4 (ps_so st)),
    let P4 : list byte := to_bytes (d_prog d4) in
    forall (PAY4 : bytes_at psegsUS m4 (ac_pay F) P4),
    forall (CFG4 : bytes_at psegsUS m4 (ac_cfg F) (to_bytes (d_cfg d4))),
    forall (IB14 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + zlength (d_cfg d4) <= ac_pay F),
    forall (IB34 : ac_pay F + zlength (d_prog d4) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR4 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t d4)))]),
    forall (UP4 : stdout_ptr_cells m4),
    forall (UR4 : prelro_cells0 m4),
    forall (SYS4 : TrampSysStmtSU.sys_cells m4 (zt_sys (d_t d4))),
    forall (SB4 : sbufs_cellsSU m4),
    forall (MEMI4 : mem_inv psegsUS m4),
    forall (ST4m : stk psegsUS m4 (ac_lo F) (ac_sp F)),
    forall (AUX4 : rauxv_ok m4 (ac_ab F)),
    forall (G234 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → h_p (nthN i (d_h d4) h_empty) = Some (ZO_gz g) → GzBoundS.gz_runU (d_steps d4) g),
    forall (WFC4 : vmc_wf c4),
    forall (PRE4 : u8_pre (ac_sp F + SU_V_OFF) c4 P4),
    forall (PPOS4 : 0 < ac_pay F),
    forall (PTOP4 : ac_pay F + zlength (d_prog d4) <= ATOP),
    forall (E41 : mv_prog c4 = ac_pay F),
    forall (E42 : mv_prog_len c4 = zlength (d_prog d4)),
    forall (E43 : mv_pc c4 = d_pc d4),
    forall (E44 : mv_op_off c4 = d_op_off d4),
    forall (E45 : mv_frame_end c4 = d_fe d4),
    forall (EB4 : mv_bits c4 = d_bits d4),
    forall (ENB4 : mv_nbits c4 = d_nbits d4),
    forall (PB4' : u8ro psegsUS m4 (mv_prog c4) P4),
    forall (FOK4 : dsl_flag_spec_r2.flag_ok c4),
    forall (STlo4 : stk psegsUS m4 (ac_lo F) (ac_sp F - SU_DS_FRAME)),
    forall (SThi4 : stk psegsUS m4 (ac_sp F - SU_DS_FRAME) (ac_sp F)),
    let wb : bool := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d4).1 in
    forall (FV : Z.b2z wb = dsl_flag_spec_r2.flag_val c4 (to_bytes (d_prog d4))),
    let d5 : DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d4).2 in
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 (dsl_flag_spec_r2.flag_vmc c4 (to_bytes (d_prog d4)))),
    forall (WF5 : vm_wf d5),
    forall (DK5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d4 d5),
    forall (MF5 : mf 0 d4 d5),
    forall (DI5 : dinv d5),
    forall (y51 : word),
    forall (y511 : word),
    forall (y512 : word),
    forall (y513 : word),
    forall (m5 : mem),
    forall (MU5 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F + SU_V_OFF + 576, ac_sp F + SU_V_OFF + 584); (ac_sp F - SU_DS_FRAME - 16, ac_sp F - SU_DS_FRAME)] m4 m5),
    forall (WM5 : wmono psegsUS m4 m5),
    forall (MI5 : mem_inv psegsUS m5),
    let c5 : vmc := dsl_flag_spec_r2.flag_vmc c4 P4 in
    forall (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c5),
    forall (PB5 : u8ro psegsUS m5 (mv_prog c4) P4),
    forall (STlo5 : stk psegsUS m5 (ac_lo F) (ac_sp F - SU_DS_FRAME)),
    forall (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)),
    forall (DST5 : d_steps d5 = d_steps d4),
    forall (KP : d_prog d5 = d_prog d4),
    forall (KC : d_cfg d5 = d_cfg d4),
    forall (KFE : d_fe d5 = d_fe d4),
    forall (KH : d_h d5 = d_h d4),
    forall (KT : d_t d5 = d_t d4),
    forall (KA : d_arena d5 = d_arena d4),
    forall (KB : d_blocks d5 = d_blocks d4),
    forall (KS : d_sched32 d5 = d_sched32 d4),
    forall (KN : d_alloc_n d5 = d_alloc_n d4),
    forall (KOB : d_out_bytes d5 = d_out_bytes d4),
    forall (KOW : d_out_written d5 = d_out_written d4),
    forall (KDG : d_digest d5 = d_digest d4),
    forall (KTE : d_terse d5 = d_terse d4),
    forall (MC5 : MemInvSUc librep hp F d5 st m5 c5),
    forall (SV5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)),
    forall (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc]),
    forall (PRA23 : presSU F (winArmSU F) m2 m3),
    forall (PRA34 : presSU F (winArmSU F) m3 m4),
    forall (PRA45 : presSU F (winArmSU F) m4 m5),
    forall (PRA5 : presSU F (winArmSU F) m m5),
    forall (M5 : mf 0 d d5),
    forall (MFA : arm_frame d d5),
    forall (NR : 0 <= u mod 4097 < 4097),
    evt psegsUS (λ ms' : machine_state, implM psegsUS (match GzRdArmsS.gz_of (Some (slot, e)) with | Some (slot0, n, g) => bindD (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, GzReadFuel.rd_look StrError.strerror_m) (λ G : Type, GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL (if wb then 4294967297 else b mod 17) (if wb then 4294967296 else if negb ((if wb then 4294967297 else b mod 17) =? 0) && (Z.of_N SC_IO <? (if wb then 4294967297 else b mod 17) * (u mod 4097)) then Z.of_N SC_IO / (if wb then 4294967297 else b mod 17) else u mod 4097) g)) (λ '(r, bytes, g'), bindD (ZArmsGen.hstore slot0 K_GZ (ZO_gz g') n) (λ _ : (), bindD (znote ps_so set_so_ps (s "gz_fread size=" ++ udecZ (if wb then 0 else if wb then 4294967297 else b mod 17) ++ s " n=" ++ udecZ (if wb then 0 else if wb then 4294967296 else if negb ((if wb then 4294967297 else b mod 17) =? 0) && (Z.of_N SC_IO <? (if wb then 4294967297 else b mod 17) * (u mod 4097)) then Z.of_N SC_IO / (if wb then 4294967297 else b mod 17) else u mod 4097) ++ s " ov=" ++ sdecZ (if wb then 1 else 0) ++ s " rc=" ++ udecZ r ++ s " err=" ++ sdecZ (GzRdArmsS.gz_errS g') ++ s " eof=" ++ sdecZ (GzRdArmsS.gz_eofS g') ++ [10])) (λ _ : (), bindD (if negb wb && (0 <? r) then zreport ps_so set_so_ps (s "  data") 0 (firstn (Z.to_nat (r * (if wb then 4294967297 else b mod 17))) bytes) else ret ()) (λ _ : (), ret (if (r =? 0) && (wb || negb ((if wb then 4294967297 else b mod 17) =? 0) && negb ((if wb then 4294967296 else if negb ((if wb then 4294967297 else b mod 17) =? 0) && (Z.of_N SC_IO <? (if wb then 4294967297 else b mod 17) * (u mod 4097)) then Z.of_N SC_IO / (if wb then 4294967297 else b mod 17) else u mod 4097) =? 0)) && negb (GzRdArmsS.gz_errS g' =? Z_OK) && negb (GzRdArmsS.gz_errS g' =? Z_BUF_ERROR) then DSL_LIBERR else DSL_OK))))) | None => ret DSL_SKIP end d5) st (arm_postSU librep hp F 40 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') (MS (mkR y51 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 2) (Z_to_bv 64 (Z.b2z wb)) y511 y512 y513 z14 z15 a6 a7 s2 (Z_to_bv 64 pv) (Z_to_bv 64 (u mod 4097)) (Z_to_bv 64 b) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 S40_RET_FLAG) fc None m5 (seg_rom psegsUS)).
  Proof.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZall GR XK FSZ A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 d2 c2 MC2 pv A0R FOUND MU2 WM2 PR2 MF2 DI2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 P2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 G232 WFC2 PRE2 PPOS2 PTOP2 E21 E22 E23 E24 E25 PB2 b UB3 d3 c3 REL3 WF3 K3 CH3 y81 y82 y83 m3 MU3 WM3 MI3 V3 PB3 BR PC2 PS3 MF3 DI3 ST3 DST3 KP3 KC3 KFE3 KH3 KT3 KA3 KB3 KS3 KN3 KOB3 KOW3 KDG3 KTE3 MC3 LA3 LBL3 NL3 LR3 m4 z1 z11 z12 z13 z14 z15 u U16R d4 c4 NL4 LR4 DK4 PS4 MU4 WM4 PC3 MF4 DI4 MC4 DST4 KP4 KC4 KFE4 KH4 KT4 KA4 KB4 KS4 KN4 KOB4 KOW4 KDG4 KTE4 LA4 LBL4 V4m REL4m WF4m CH4m SCR4 HP4 CB4 LR4m AEF4 SO4 P4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4m AUX4 G234 WFC4 PRE4 PPOS4 PTOP4 E41 E42 E43 E44 E45 EB4 ENB4 PB4' FOK4 STlo4 SThi4 wb FV d5 REL5 WF5 DK5 MF5 DI5 y51 y511 y512 y513 m5 MU5 WM5 MI5 c5 V5 PB5 STlo5 ST5 DST5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC5 SV5 LOC5 PRA23 PRA34 PRA45 PRA5 M5 MFA NR.
     
    assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
    destruct FOUND as (SL & EE & HK & HPN & HPA & P0). rewrite <- PVE in HPA, P0.
     
    assert (DF2 : d_h d2 = d_h d /\ d_blocks d2 = d_blocks d /\ d_alloc_n d2 = d_alloc_n d
                  /\ d_out_bytes d2 = d_out_bytes d /\ d_steps d2 = d_steps d /\ d_t d2 = d_t d).
    { unfold d2. destruct d; cbn; repeat split. }
    destruct DF2 as (DH2 & DB2 & DN2 & DO2 & DS2 & DT2).
    assert (DH5 : d_h d5 = d_h d) by (rewrite KH, KH4, KH3; exact DH2).
    assert (DB5 : d_blocks d5 = d_blocks d) by (rewrite KB, KB4, KB3; exact DB2).
    assert (DN5 : d_alloc_n d5 = d_alloc_n d) by (rewrite KN, KN4, KN3; exact DN2).
    assert (DO5 : d_out_bytes d5 = d_out_bytes d) by (rewrite KOB, KOB4, KOB3; exact DO2).
    assert (DT5 : d_t d5 = d_t d) by (rewrite KT, KT4, KT3; exact DT2).
    assert (DS5 : d_steps d5 = d_steps d) by (rewrite DST5, DST4, DST3; exact DS2).
    assert (MH5 : mv_h c5 = mv_h c) by (unfold c5, c4, c3, c2, dsl_flag_spec_r2.flag_vmc; vmcbn; reflexivity).
    assert (PWS5 : pws c5 = pws c) by (unfold pws; rewrite MH5; reflexivity).
     
    destruct (proj1 (MemInvSUc_NL librep hp F d5 st m5 c5) MC5) as (LAc & LBLc & MNLc & LRc).
    pose proof MNLc as (Vc & RELc & WFc & CHc & SCRc & HPc & BRKc & AEFc & SOc & PAYc & CFGc & B1c & B2c & B3c & ERRc
                        & SOPc & PREc & SYSc & SBc & MEMIc & STc & AUXc & GZBc).
     
    lazymatch type of GZBc with _ /\ _ => destruct GZBc as [GZBc ASTRc] | _ => idtac end.
    destruct (LR_KINDS m5 d5 (pws c5) LAc LBLc LRc) as (KEc & KGc & _).
    assert (EIN : In e (d_h d5)).
    { rewrite DH5, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WFc) as HL. rewrite DH5 in HL. lia. }
    pose proof (KEc e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
    destruct (proj1 KGZ HK) as (g & HPG).
    assert (HPGc : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_gz g)) by (rewrite DH5, <- EE; exact HPG).
    assert (EN5 : nthN slot (d_h d5) h_empty = e) by (rewrite DH5; symmetry; exact EE).
    pose proof (KGc slot g SL HPGc) as HINVc. rewrite PWS5, <- PVE in HINVc.
    pose proof HINVc as (GRH & GRD & GWR).
    pose proof GRH as (pa0 & ma0 & ia0 & oa0 & nx0 & st00 & jk0 & hw0 & ef0 & rs0 & fn0 & ni00 & no00 & ao0 & pd10 & pd20
                      & zr10 & zr20 & (k0 & Hk0 & HA0 & Hn0) & _).
    assert (K0F : In k0 (ac_lb F ++ LAc ++ LBLc)).
    { apply in_or_app; right; apply in_or_app; right. exact (LibBlkMap.bmap_In _ _ _ _ Hk0). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPc K0F) as (KR1 & KR2 & KR3 & KR4 & KR5).
    assert (PVA : pv + 248 <= ATOP) by (clear - KR4 HA0 Hn0; lia).
    assert (PTR : 0 < pv /\ pv mod 8 = 0)
      by (split; [clear - P0; lia| rewrite <- HA0; clear - KR1 KR2 KR3 KR4 KR5; Z.div_mod_to_equations; lia]).
     
    cbn [GzRdArmsS.gz_of]. rewrite HPG. cbv iota zeta.
    remember wb as ovb eqn:OVE.
    set (cz := b mod 17) in *.
    assert (CR : 0 <= cz < 17) by (apply Z.mod_pos_bound; lia).
     
    match goal with |- evt _ ?Q (MS (mkR ?y1 ?y2 ?y3 ?y4 ?y5 ?y6 ?y7 ?y8 _ _ ?y11 ?y12 ?y13 ?y14 ?y15 ?y16 ?y17 _ _ _ _ _
                                       ?y23 ?y24 ?y25 ?y26 ?y27 ?y28 ?y29 ?y30 ?y31) ?FR0 _ ?fc0 None ?m0 _) =>
      enough (GEN : forall z10 z11 z12 : word,
                evt psegsUS Q (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 (Z_to_bv 64 (if ovb then 0 else cz)) z10 z11 z12
                                      y13 y14 y15 y16 y17 (Z_to_bv 64 (Z.b2z ovb)) (Z_to_bv 64 pv)
                                      (Z_to_bv 64 (if ovb then 0 else clamp40U (u mod 4097) cz))
                                      (Z_to_bv 64 (if ovb then 4294967297 else cz))
                                      (Z_to_bv 64 (if ovb then 4294967296 else clamp40U (u mod 4097) cz))
                                      y23 y24 y25 y26 y27 y28 y29 y30 y31)
                                 FR0 (Z_to_bv 64 S40_CALL) fc0 None m0 (seg_rom psegsUS)))
    end.
    { eapply (ss40_s4 _ (ac_sp F - SU_DS_FRAME) pv (Z.b2z ovb) m5 FR fc); [exact A0R| exact (b2z_01_40 ovb)| | |].
      - intros PZ. exfalso. clear - PZ P0. lia.
      - intros PNZ FZ. destruct ovb; [cbn in FZ; discriminate FZ|].
        eapply (ss40_clamp _ (ac_sp F - SU_DS_FRAME) b (u mod 4097) m5 FR fc);
          [exact BR| clear - NR; lia| exact MI5| exact (k17_cell40 m5 MI5)|].
        intros q10 q11 q12. exact (GEN _ _ _).
      - intros PNZ F1. destruct ovb; [| cbn in F1; discriminate F1]. exact (GEN _ _ _). }
    intros w10 w11 w12.
    apply ss40_s5. apply evt_done.
     
    assert (ESC : Z.of_N SC_IO = 32768) by reflexivity.
    rewrite ESC.
    assert (ECL : (if ovb then 4294967296
                   else if negb ((if ovb then 4294967297 else cz) =? 0)
                           && (32768 <? (if ovb then 4294967297 else cz) * (u mod 4097))
                        then 32768 / (if ovb then 4294967297 else cz) else u mod 4097)
                  = (if ovb then 4294967296 else clamp40U (u mod 4097) cz)).
    { destruct ovb; [reflexivity|]. cbv iota. symmetry. apply clamp_model40; lia. }
    rewrite ECL.
    set (szv := if ovb then 4294967297 else cz) in *.
    set (niv := if ovb then 4294967296 else clamp40U (u mod 4097) cz) in *.
    assert (NIR : 0 <= niv < 2^64).
    { unfold niv. destruct ovb; [split; [apply Z.leb_le| apply Z.ltb_lt]; reflexivity|].
      pose proof (clamp_range40 (u mod 4097) cz NR CR) as CL. clear - CL. lia. }
    destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_READ) as [RD|NRD].
    -  
      exact (su40_read F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZall GR XK FSZ A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 MC2 A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 DI2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 G232 WFC2 PRE2 PPOS2 PTOP2 E21 E22 E23 E24 E25 PB2 UB3 REL3 WF3 K3 CH3 y81 y82 y83 m3 MU3 WM3 MI3 V3 PB3 BR PC2 PS3 MF3 DI3 ST3 DST3 KP3 KC3 KFE3 KH3 KT3 KA3 KB3 KS3 KN3 KOB3 KOW3 KDG3 KTE3 MC3 LA3 LBL3 NL3 LR3 m4 z1 z11 z12 z13 z14 z15 U16R NL4 LR4 DK4 PS4 MU4 WM4 PC3 MF4 DI4 MC4 DST4 KP4 KC4 KFE4 KH4 KT4 KA4 KB4 KS4 KN4 KOB4 KOW4 KDG4 KTE4 LA4 LBL4 V4m REL4m WF4m CH4m SCR4 HP4 CB4 LR4m AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4m AUX4 G234 WFC4 PRE4 PPOS4 PTOP4 E41 E42 E43 E44 E45 EB4 ENB4 PB4' FOK4 STlo4 SThi4 ovb OVE FV REL5 WF5 DK5 MF5 DI5 y51 y511 y512 y513 m5 MU5 WM5 MI5 V5 PB5 STlo5 ST5 DST5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC5 SV5 LOC5 PRA23 PRA34 PRA45 PRA5 M5 MFA NR PVE DH2 DB2 DN2 DO2 DS2 DT2 DH5 DB5 DN5 DO5 DT5 DS5 MH5 PWS5 LAc LBLc MNLc LRc Vc RELc WFc CHc SCRc HPc BRKc AEFc SOc PAYc CFGc B1c B2c B3c ERRc SOPc PREc SYSc SBc MEMIc STc AUXc GZBc KEc KGc EIN KGZ g HPG HPGc EN5 HINVc GRH GRD GWR pa0 ma0 ia0 oa0 nx0 st00 jk0 hw0 ef0 rs0 fn0 ni00 no00 ao0 pd10 pd20 zr10 zr20 k0 Hk0 HA0 Hn0 K0F KR1 KR2 KR3 KR4 KR5 PVA PTR CR w10 w11 w12 ESC ECL NIR RD).
    -  
      exact (su40_write F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZall GR XK FSZ A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 MC2 A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 DI2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 G232 WFC2 PRE2 PPOS2 PTOP2 E21 E22 E23 E24 E25 PB2 UB3 REL3 WF3 K3 CH3 y81 y82 y83 m3 MU3 WM3 MI3 V3 PB3 BR PC2 PS3 MF3 DI3 ST3 DST3 KP3 KC3 KFE3 KH3 KT3 KA3 KB3 KS3 KN3 KOB3 KOW3 KDG3 KTE3 MC3 LA3 LBL3 NL3 LR3 m4 z1 z11 z12 z13 z14 z15 U16R NL4 LR4 DK4 PS4 MU4 WM4 PC3 MF4 DI4 MC4 DST4 KP4 KC4 KFE4 KH4 KT4 KA4 KB4 KS4 KN4 KOB4 KOW4 KDG4 KTE4 LA4 LBL4 V4m REL4m WF4m CH4m SCR4 HP4 CB4 LR4m AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4m AUX4 G234 WFC4 PRE4 PPOS4 PTOP4 E41 E42 E43 E44 E45 EB4 ENB4 PB4' FOK4 STlo4 SThi4 ovb OVE FV REL5 WF5 DK5 MF5 DI5 y51 y511 y512 y513 m5 MU5 WM5 MI5 V5 PB5 STlo5 ST5 DST5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC5 SV5 LOC5 PRA23 PRA34 PRA45 PRA5 M5 MFA NR PVE DH2 DB2 DN2 DO2 DS2 DT2 DH5 DB5 DN5 DO5 DT5 DS5 MH5 PWS5 LAc LBLc MNLc LRc Vc RELc WFc CHc SCRc HPc BRKc AEFc SOc PAYc CFGc B1c B2c B3c ERRc SOPc PREc SYSc SBc MEMIc STc AUXc GZBc KEc KGc EIN KGZ g HPG HPGc EN5 HINVc GRH GRD GWR pa0 ma0 ia0 oa0 nx0 st00 jk0 hw0 ef0 rs0 fn0 ni00 no00 ao0 pd10 pd20 zr10 zr20 k0 Hk0 HA0 Hn0 K0F KR1 KR2 KR3 KR4 KR5 PVA PTR CR w10 w11 w12 ESC ECL NIR NRD).
  Qed.

  Theorem su40_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 40%N.
  Proof.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    assert (FSZ0 : (28 <= 40)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX).
    { intros H. first [ exact (FSZ H) | exact (proj1 (FSZ H)) ]. }
    rename FSZ into FSZall. rename FSZ0 into FSZ.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((40 =? 27)%N) with false. change ((28 <=? 40)%N) with true. cbv iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))).
    rewrite Z40S. unfold GzRdArmsS.op_gz_fread.
    rewrite S40_ENTRY_arm.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss40_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (hget0_siteSU_proof.hget0_siteSU_proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
                librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d st m c K_GZ (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU40_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pc40. pose proof (vw_cur _ (di_wf _ DI)) as CUR. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (DI2 : dinv d2).
    { apply dinv_sd_pc40; [exact DI|]. pose proof (vw_cur _ (di_wf _ DI)) as CUR.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even S40_RET_HGET) by (clear; unfold S40_RET_HGET; cbn; lia).
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & G232).
     
    lazymatch type of G232 with _ /\ _ => destruct G232 as [G232 ASTR2] | _ => idtac end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.u8_pre_ofA hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (E21 & E22 & E23 & E24 & E25 & _).
    set (P2 := to_bytes (d_prog d2)) in *.
    assert (PB2 : u8ro psegsUS m2 (mv_prog c2) P2) by (rewrite E21; exact PAY2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UB3 & REL3 & WF3 & K3).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ (A26D.choiceD 17)); [intros st0; apply A26D.dsl_choice_run|].
    assert (CH3 : A26D.choiceD 17 d2 = ((Z.to_N (fst (A26D.u8D d2)) mod 17)%N, snd (A26D.u8D d2)))
      by (unfold A26D.choiceD; destruct (A26D.u8D d2); reflexivity).
    rewrite CH3. cbn [fst snd].
    set (b := fst (A26D.u8D d2)) in *. set (d3 := snd (A26D.u8D d2)) in *.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    apply ss40_s1.
    eapply evt_cut; [eapply (U_u8.dsl_u8_spec (ac_sp F + SU_V_OFF) c2 P2 m2); [exact V2| exact PB2| exact MEMI2| exact PRE2]|].
    cbv beta. intros ms3 (y81 & y82 & y83 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
    rewrite (ret_pc_even S40_RET_U8) by (clear; unfold S40_RET_U8; cbn; lia).
    rewrite <- UB3.
    set (c3 := set_pc c2 (U_u8.u8_pc c2)) in *.
    assert (BR : 0 <= b < 256) by (rewrite UB3; apply U_u8.u8_val_range).
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d2) as PS3. fold d3 in PS3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS3 PC2) as MF3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; split; [unfold SU_V_OFF; lia| exact I]]. }
    assert (DST3 : d_steps d3 = d_steps d2)
      by exact (af_steps _ _ (mf_arm_frame 0 d2 d3 MF3 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof K3 as (KP3 & KC3 & KFE3 & KH3 & KT3 & KA3 & KB3 & KS3 & KN3 & KOB3 & KOW3 & KDG3 & KTE3).
    assert (MC3 : MemInvSUc librep hp F d3 st m3 c3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m2 m3 _ c2 c3 AOK MC2 MU3 WM3);
        try first [exact MI3| exact ST3| exact V3| exact REL3| exact WF3| exact KA3| exact KH3| exact KT3| exact KB3| exact KP3
                  | exact KC3| exact KS3| exact KN3| exact DST3| exact (Z.eq_le_incl _ _ (eq_sym DST3))| reflexivity].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_nil. }
    apply evt_done.
     
    destruct (proj1 (MemInvSUc_NL librep hp F d3 st m3 c3) MC3) as (LA3 & LBL3 & NL3 & LR3).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ (A26D.boundedD 4096)); [intros st0; apply A26D.dsl_bounded_run|].
    rewrite bnd40. cbn [fst snd].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    apply ss40_s2.
    change AddrUS.f_dsl_bounded with U_u16_SU.SU_DSL_BOUNDED.
    eapply (SU_A18_proof.bstep18U librep hp LR_FRAME LR_VM F d3 st m3 c3 LA3 LBL3 4096); [exact AOK| exact NL3| exact LR3| lia|].
    intros m4 z1 z11 z12 z13 z14 z15 U16R NL4 LR4 DK4 PS4 MU4 WM4.
    rewrite (ret_pc_even S40_RET_BND) by (clear; unfold S40_RET_BND; cbn; lia).
    set (u := fst (A26D.u16D d3)) in *. set (d4 := snd (A26D.u16D d3)) in *.
    set (c4 := set_pc c3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c3 (to_bytes (d_prog d3)))) in *.
    change (4096 + 1) with 4097.
    assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF3); pose proof (mf_fe _ _ _ MF3); lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS4 PC3) as MF4.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS4 PC3 DI3) as DI4.
    assert (MC4 : MemInvSUc librep hp F d4 st m4 c4)
      by exact (proj2 (MemInvSUc_NL librep hp F d4 st m4 c4) (ex_intro _ LA3 (ex_intro _ LBL3 (conj NL4 LR4)))).
    assert (DST4 : d_steps d4 = d_steps d3)
      by exact (af_steps _ _ (mf_arm_frame 0 d3 d4 MF4 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof DK4 as (KP4 & KC4 & KFE4 & KH4 & KT4 & KA4 & KB4 & KS4 & KN4 & KOB4 & KOW4 & KDG4 & KTE4).
    apply evt_done.
     
    pose proof MC4 as (LA4 & LBL4 & V4m & REL4m & WF4m & CH4m & SCR4 & HP4 & CB4 & LR4m & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24
                       & IB34 & ERR4 & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4m & AUX4 & G234).
     
    lazymatch type of G234 with _ /\ _ => destruct G234 as [G234 ASTR4] | _ => idtac end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.u8_pre_ofA hp F d4 st m4 c4 LA4 LBL4 AOK V4m REL4m WF4m CH4m HP4 IB14 IB24 IB34) as (WFC4 & PRE4 & PPOS4 & PTOP4).
    pose proof REL4m as (E41 & E42 & E43 & E44 & E45 & _).
    pose proof REL4m as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB4 & ENB4).
    set (P4 := to_bytes (d_prog d4)) in *.
    assert (PB4' : u8ro psegsUS m4 (mv_prog c4) P4) by (rewrite E41; exact PAY4).
    assert (FOK4 : dsl_flag_spec_r2.flag_ok c4).
    { pose proof (vw_bits _ WF4m) as RB. pose proof (vw_nbits _ WF4m) as RNB. unfold dsl_flag_spec_r2.flag_ok. rewrite EB4, ENB4. lia. }
    destruct (stk_split _ _ _ (ac_sp F - SU_DS_FRAME) _ ST4m ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STlo4 SThi4].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4m WF4m) as (FV & REL5 & WF5 & DK5).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_mf d4 (DinvKeepD.dinv_pc d4 DI4)) as MF5. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD_dinv d4 DI4) as DI5.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD); [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dsl_flag_run|].
    set (wb := fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d4)) in *. set (d5 := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.flagD d4)) in *.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    apply ss40_s3.
    eapply evt_cut.
    { eapply (dsl_flag_spec_r2_proof.dsl_flag_spec_r2 (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) c4 P4 (ac_lo F) m4 FR fc);
        [exact V4m| exact PB4'| exact MEMI4| exact PRE4| exact FOK4| exact STlo4| unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
        | unfold SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia
        | clear - E41 E42 PTOP4 ALO; unfold zlength in *; lia]. }
    cbv beta. intros ms5 (y51 & y511 & y512 & y513 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5 & STlo5).
    rewrite (ret_pc_even S40_RET_FLAG) by (clear; unfold S40_RET_FLAG; cbn; lia).
    rewrite <- FV. unfold wz.
    set (c5 := dsl_flag_spec_r2.flag_vmc c4 P4) in *.
    assert (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STlo5| eapply stk_transport_disjoint; [exact SThi4| exact MU5| exact WM5| cbn; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]
          | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia]).
    assert (DST5 : d_steps d5 = d_steps d4)
      by exact (af_steps _ _ (mf_arm_frame 0 d4 d5 MF5 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof DK5 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC5 : MemInvSUc librep hp F d5 st m5 c5).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d5 st m4 m5 _ c4 c5 AOK MC4 MU5 WM5);
        try first [exact MI5| exact ST5| exact V5| exact REL5| exact WF5| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                  | exact KS| exact KN| exact DST5| exact (Z.eq_le_incl _ _ (eq_sym DST5))
                  | (subst c5; unfold dsl_flag_spec_r2.flag_vmc; vmcbn; reflexivity)].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_nil. }
     
    assert (SV5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_40 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU5| exact WM5
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia]. }
    assert (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [| exact MU5| exact WM5
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
    assert (PRA23 : presSU F (winArmSU F) m2 m3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.presSU_arm F st LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | intros iv []].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_nil. }
    assert (PRA34 : presSU F (winArmSU F) m3 m4)
      by exact (SU_A18_proof.presSU_w18U F st (LA3 ++ LBL3) m3 m4 AOK
                  ltac:(destruct NL3 as (_ & _ & _ & _ & _ & HP3 & _); exact HP3) MU4 WM4).
    assert (PRA45 : presSU F (winArmSU F) m4 m5).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.presSU_arm F st LA4 LBL4 m4 m5 _ []); [exact HP4| exact AOK| exact MU5| exact WM5| | intros iv []].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_nil. }
    assert (PRA5 : presSU F (winArmSU F) m m5).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply presSU_monoG40; [exact PR2| intros q X; left; exact X]|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA23|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA34| exact PRA45]. }
    assert (M5 : mf 0 d d5).
    { assert (M3 : mf (0 + 0) d d3) by (apply (mf_trans 0 0 d d2 d3); [exact MF2| exact MF3| lia| lia]).
      assert (M4 : mf (0 + 0 + 0) d d4) by (apply (mf_trans (0 + 0) 0 d d3 d4); [exact M3| exact MF4| lia| lia]).
      exact (mf_trans (0 + 0 + 0) 0 d d4 d5 M4 MF5 ltac:(lia) ltac:(lia)). }
    assert (MFA : arm_frame d d5) by (apply (mf_arm_frame 0 d d5 M5); unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia).
    assert (NR : 0 <= u mod 4097 < 4097) by (apply Z.mod_pos_bound; lia).
    rewrite (choice_val40 b 17) by lia. change (Z.of_N 17) with 17.
    rewrite (choice_val40 u 4097) by lia. change (Z.of_N 4097) with 4097.
     
    destruct w as [[slot e]|].
    2: { eapply (ss40_s4 _ (ac_sp F - SU_DS_FRAME) pv (Z.b2z wb) m5 FR fc); [exact A0R| exact (b2z_01_40 wb)| | |].
         -  
           intros PZ. apply evt_done.
           cbn [GzRdArmsS.gz_of]. cbv iota. apply implMD_ret. apply evt_done.
           unfold arm_postSU.
           do 31 eexists. split; [reflexivity|].
           split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
           split; [exists c5; exact MC5|].
           split; [exact SV5|]. split; [exact LOC5|]. split; [exact PRA5| exact MFA].
         - intros PNZ. exfalso. apply PNZ. reflexivity.
         - intros PNZ. exfalso. apply PNZ. reflexivity. }
     
    exact (su40_found F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM FSZall GR XK FSZ A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 MC2 A0R FOUND MU2 WM2 PR2 MF2 DI2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 G232 WFC2 PRE2 PPOS2 PTOP2 E21 E22 E23 E24 E25 PB2 UB3 REL3 WF3 K3 CH3 y81 y82 y83 m3 MU3 WM3 MI3 V3 PB3 BR PC2 PS3 MF3 DI3 ST3 DST3 KP3 KC3 KFE3 KH3 KT3 KA3 KB3 KS3 KN3 KOB3 KOW3 KDG3 KTE3 MC3 LA3 LBL3 NL3 LR3 m4 z1 z11 z12 z13 z14 z15 U16R NL4 LR4 DK4 PS4 MU4 WM4 PC3 MF4 DI4 MC4 DST4 KP4 KC4 KFE4 KH4 KT4 KA4 KB4 KS4 KN4 KOB4 KOW4 KDG4 KTE4 LA4 LBL4 V4m REL4m WF4m CH4m SCR4 HP4 CB4 LR4m AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4m AUX4 G234 WFC4 PRE4 PPOS4 PTOP4 E41 E42 E43 E44 E45 EB4 ENB4 PB4' FOK4 STlo4 SThi4 FV REL5 WF5 DK5 MF5 DI5 y51 y511 y512 y513 m5 MU5 WM5 MI5 V5 PB5 STlo5 ST5 DST5 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC5 SV5 LOC5 PRA23 PRA34 PRA45 PRA5 M5 MFA NR).
  Qed.

  Theorem SU_A40_proof : SU_A40.SU_A40_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold SU_A40.SU_A40_stmt. eapply arm_stmtSUxB_of0; [exact su40_core | exact BK40S | exact BKK40S].
  Qed.
End SU40.
