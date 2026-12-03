(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import PrimString PrimInt63.
From Stdlib Require Uint63.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzBoundS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase F_pop_arg F_printf_iface StdioFiles F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzWriteSAU GzVprintfSAU GzStateAU GzStateKeepAU GzDpostSeqAU GzRclientLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfKitAU GzVprintfPhasesAU GzVprintfStepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfHeadStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation pargA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg.
Module PM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

 
 
 
Definition gzv_s_regA (slot : word) (s : list Z) (x : Z) : Prop :=
  bv_unsigned slot <= x
  < bv_unsigned slot + Prelim.zlength s + 1 + (- (bv_unsigned slot + Prelim.zlength s + 1)) mod 8.

Fixpoint gzv_args_regA (slots : list word) (args : list pargA) (x : Z) : Prop :=
  match args with
  | [] => False
  | a :: args' =>
      match slots with
      | [] => False
      | w :: slots' =>
          match a with
          | PM.PA_s s => gzv_s_regA w s x \/ gzv_args_regA slots' args' x
          | _ => gzv_args_regA slots' args' x
          end
      end
  end.

 
Lemma gzv_reads_existA : forall (m : mem) (n : nat) (a : Z),
  0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
  (forall i, (i < n)%nat -> Mem.mrd psegsAUS m (Mem.wa (a + Z.of_nat i)) <> None) ->
  exists bs : list byte, length bs = n /\ bytes_at psegsAUS m a bs.
Proof.
  intros m n. induction n as [| n IH]; intros a A0 A1 RD.
  - exists []. split; [reflexivity |]. apply bytes_at_nil. lia.
  - destruct (Mem.mrd psegsAUS m (Mem.wa (a + Z.of_nat 0))) as [b |] eqn:E;
      [| exfalso; exact (RD 0%nat ltac:(lia) E)].
    assert (RD' : forall i, (i < n)%nat -> Mem.mrd psegsAUS m (Mem.wa (a + 1 + Z.of_nat i)) <> None).
    { intros i Hi. replace (a + 1 + Z.of_nat i) with (a + Z.of_nat (S i)) by lia. apply RD. lia. }
    destruct (IH (a + 1) ltac:(lia) ltac:(lia) RD') as (bs & L & B).
    exists (b :: bs). split; [cbn; lia |].
    change (b :: bs) with ([b] ++ bs). apply bytes_at_app. split.
    + split; [lia |]. split; [cbn; lia |].
      intros i Hi. cbn in Hi. assert (i = 0%nat) by lia. subst i. exact E.
    + cbn [length]. replace (a + Z.of_nat 1) with (a + 1) by lia. exact B.
Qed.

 
Lemma gzv_mrd_roA : forall (m m' : mem) (x : Z),
  Mem.mem_inv psegsAUS m -> Mem.mem_inv psegsAUS m' -> Mem.ro_addr psegsAUS (Z_to_bv 64 x) = true ->
  Mem.mrd psegsAUS m' (Mem.wa x) = Mem.mrd psegsAUS m (Mem.wa x).
Proof.
  intros m m' x MI MI' RO. unfold Mem.mrd, Mem.wa.
  destruct (m' (Z_to_bv 64 x)) as [b' |] eqn:E'; [rewrite (MI' _ _ E') in RO; discriminate RO |].
  destruct (m (Z_to_bv 64 x)) as [b |] eqn:E; [rewrite (MI _ _ E) in RO; discriminate RO |].
  reflexivity.
Qed.

 
 
 
 
Definition gzv_chunkA (seg : Segment) : PrimString.string :=
  match seg_bytes seg with c :: _ => c | [] => ""%pstring end.

 
Fixpoint gzv_hexallA (s : PrimString.string) (lo : N) (n : nat) : bool :=
  match n with
  | O => true
  | S k => match hex_byte_at s lo with Some _ => gzv_hexallA s (N.succ lo) k | None => false end
  end.

Lemma gzv_hexallA_sound : forall s n lo, gzv_hexallA s lo n = true ->
  forall i, (lo <= i)%N -> (i < lo + N.of_nat n)%N -> hex_byte_at s i <> None.
Proof.
  intros s n. induction n as [| n IH]; intros lo H i Hi1 Hi2; [cbn in Hi2; lia |].
  cbn [gzv_hexallA] in H. destruct (hex_byte_at s lo) as [b |] eqn:E; [| discriminate H].
  destruct (N.eq_dec i lo) as [-> | NE]; [rewrite E; discriminate |].
  apply (IH (N.succ lo) H i); lia.
Qed.

 
Definition gzv_padhiA (P n : Z) : Z := P + n + (- (P + n)) mod 8.

 
Definition gzv_seg_rowA (seg : Segment) (wlo whi : Z) (g : Z * Z) : bool :=
  let lo := fst g in
  let hi := gzv_padhiA (fst g) (snd g) in
  (wlo <=? lo) && (hi <=? whi) && seg_readable seg
  && (match seg_bytes seg with [_] => true | _ => false end)
  && (Z.of_N (seg_base seg) =? wlo)
  && (hi - wlo <=? Uint63.to_Z (PrimString.length (gzv_chunkA seg)) / 2)
  && gzv_hexallA (gzv_chunkA seg) (Z.to_N (lo - wlo)) (Z.to_nat (hi - lo)).

Definition gzv_row_okA (g : Z * Z) : bool :=
  gzv_seg_rowA AsanUbsan_segment_000 AddrAUS.img_lo AddrAUS.seg1_lo g
  || gzv_seg_rowA AsanUbsan_segment_001 AddrAUS.seg1_lo AddrAUS.seg2_lo g
  || gzv_seg_rowA AsanUbsan_segment_002 AddrAUS.seg2_lo AddrAUS.seg3_lo g
  || gzv_seg_rowA AsanUbsan_segment_003 AddrAUS.seg3_lo AddrAUS.img_hi g.

 
Lemma gzv_rows_okA_1 :
  forallb gzv_row_okA (firstn 100 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma gzv_rows_okA_2 :
  forallb gzv_row_okA (firstn 100 (skipn 100 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma gzv_rows_okA_3 :
  forallb gzv_row_okA (skipn 200 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma gzv_rows_okA :
  forallb gzv_row_okA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A = true.
Proof.
  rewrite <- (firstn_skipn 100 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A), forallb_app,
    gzv_rows_okA_1, andb_true_l.
  rewrite <- (firstn_skipn 100 (skipn 100 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A)),
    forallb_app, gzv_rows_okA_2, andb_true_l.
  rewrite skipn_skipn. exact gzv_rows_okA_3.
Qed.

 
Lemma gzv_seg_read_hexA : forall (seg : Segment) (x : word),
  find_segment psegsAUS (bv_unsigned x) 1 = Some seg -> seg_readable seg = true -> seg_bytes seg = [gzv_chunkA seg] ->
  (Z.to_N (bv_unsigned x - Z.of_N (seg_base seg)) < Z.to_N (Uint63.to_Z (PrimString.length (gzv_chunkA seg)) / 2))%N ->
  hex_byte_at (gzv_chunkA seg) (Z.to_N (bv_unsigned x - Z.of_N (seg_base seg))) <> None ->
  exists b, memory_read psegsAUS x 1 = Some [b].
Proof.
  intros seg x FS RD SB LT HX. unfold memory_read. change (Z.of_N 1) with 1. rewrite FS, RD.
  cbv zeta. rewrite SB. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes segment_byte_at]. cbv zeta.
  match goal with |- context [N.ltb ?a ?b] => rewrite (proj2 (N.ltb_lt a b) LT) end.
  destruct (hex_byte_at (gzv_chunkA seg) (Z.to_N (bv_unsigned x - Z.of_N (seg_base seg)))) as [b |] eqn:E;
    [| exfalso; exact (HX eq_refl)].
  exists b. reflexivity.
Qed.

 
Lemma gzv_seg_row_romA : forall (seg : Segment) (wlo whi : Z) (g : Z * Z) (x : Z),
  gzv_seg_rowA seg wlo whi g = true ->
  (forall y, wlo <= y < whi -> find_segment psegsAUS y 1 = Some seg) ->
  0 <= wlo -> whi <= 2 ^ 64 ->
  fst g <= x < gzv_padhiA (fst g) (snd g) ->
  seg_rom psegsAUS (Mem.wa x) <> None.
Proof.
  intros seg wlo whi g x H FS W0 W1 Hx. unfold gzv_seg_rowA in H. cbv zeta in H.
  repeat rewrite andb_true_iff in H.
  destruct H as ((((((H1 & H2) & RD) & SB1) & B0) & LEN) & HX).
  apply Z.leb_le in H1, H2, LEN. apply Z.eqb_eq in B0.
  assert (SB : seg_bytes seg = [gzv_chunkA seg]).
  { revert SB1. unfold gzv_chunkA. destruct (seg_bytes seg) as [| c [| c' l]]; intro SB1;
      [discriminate SB1 | reflexivity | discriminate SB1]. }
  assert (UX : bv_unsigned (Mem.wa x) = x) by (apply Mem.wa_unsigned; lia).
  assert (MR : exists b, memory_read psegsAUS (Mem.wa x) 1 = Some [b]).
  { apply (gzv_seg_read_hexA seg (Mem.wa x)); rewrite ?UX, ?B0.
    - apply FS. lia.
    - exact RD.
    - exact SB.
    - lia.
    - apply (gzv_hexallA_sound _ _ _ HX); rewrite ?Z2Nat.id by lia; lia. }
  destruct MR as (b & MR).
  first [ unfold seg_rom; rewrite MR; discriminate | fail "seg_rom route" ].
Qed.

Local Ltac gzv_bval :=
  repeat match goal with
         | |- context [?x <=? ?y] => first [ rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia ]
         end.

Lemma gzv_img_orderA : 0 <= AddrAUS.img_lo /\ AddrAUS.img_lo <= AddrAUS.seg1_lo /\ AddrAUS.seg1_lo <= AddrAUS.seg2_lo
  /\ AddrAUS.seg2_lo <= AddrAUS.seg3_lo /\ AddrAUS.seg3_lo <= AddrAUS.img_hi /\ AddrAUS.img_hi <= 2 ^ 64.
Proof. repeat split; apply Z.leb_le; vm_compute; reflexivity. Qed.

 
Lemma gzv_glob_slack_romA : forall P n x,
  In (P, n) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A ->
  P <= x < P + n + (- (P + n)) mod 8 -> seg_rom psegsAUS (Mem.wa x) <> None.
Proof.
  intros P n x I Hx.
  pose proof gzv_rows_okA as R. rewrite forallb_forall in R. specialize (R (P, n) I).
  pose proof gzv_img_orderA as (O0 & O1 & O2 & O3 & O4 & O5).
  assert (HX : fst (P, n) <= x < gzv_padhiA (fst (P, n)) (snd (P, n))) by (cbn [fst snd]; unfold gzv_padhiA; lia).
  unfold gzv_row_okA in R. repeat rewrite orb_true_iff in R.
  destruct R as [[[R | R] | R] | R].
  - apply (gzv_seg_row_romA _ _ _ _ x R); [| lia | lia | exact HX].
    intros y Hy. rewrite p_find_segment_1 by lia. gzv_bval. reflexivity.
  - apply (gzv_seg_row_romA _ _ _ _ x R); [| lia | lia | exact HX].
    intros y Hy. rewrite p_find_segment_1 by lia. gzv_bval. reflexivity.
  - apply (gzv_seg_row_romA _ _ _ _ x R); [| lia | lia | exact HX].
    intros y Hy. rewrite p_find_segment_1 by lia. gzv_bval. reflexivity.
  - apply (gzv_seg_row_romA _ _ _ _ x R); [| lia | lia | exact HX].
    intros y Hy. rewrite p_find_segment_1 by lia. gzv_bval. reflexivity.
Qed.

 
Lemma gzv_pad8_monoA : forall a b, a <= b -> a + (- a) mod 8 <= b + (- b) mod 8.
Proof. intros a b H. Z.div_mod_to_equations. lia. Qed.

Section GzipPrintfHeadStepAU.
  Context {rc : runConstT}.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).
  Variable str_out : Z -> Z -> Prop.
  Variables (GZVACATE_DEPTH_A AMEMMOVE_DEPTH_A ICVSN_DEPTH_A : Z).
   
  Variable FOK : list Z -> list pargA -> list Z -> Z -> Prop.
   
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  #[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
  #[local] Notation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Notation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation whandleA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Notation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Notation gzfpA := GzStateBlkA.gzfpA.
  #[local] Notation blocksA := GzCallAU.gz_blocksA.
  #[local] Notation args_vpA := (GzVprintfSAU.args_vpA sched_fp errno_addrA sys_fpA aclientS).
  #[local] Notation GZ_OFF_MAX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_OFF_MAX.
  #[local] Notation STK := (GzVprintfSAU.GZVPRINTF_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                              GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A GZVACATE_DEPTH_A
                              AMEMMOVE_DEPTH_A ICVSN_DEPTH_A).
  #[local] Notation preA := (GzVprintfPhasesAU.gzv_preA AHEAPS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                              errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS gz_defrep
                              gz_infrep gz_rhinv aclientS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                              GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A str_out GZVACATE_DEPTH_A
                              AMEMMOVE_DEPTH_A ICVSN_DEPTH_A FOK).
  #[local] Notation midA size_ok := (GzipPrintfHeadStateAU.state AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
                              errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                              aresv_okS LOCPS gz_defrep gz_infrep aclientS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
                              TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A
                              GZVACATE_DEPTH_A AMEMMOVE_DEPTH_A ICVSN_DEPTH_A size_ok).

   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                     errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : GzCallAU.GZA_APRES_STK psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_LOCALE : GzCallAU.GZA_LOCALE_WR psegsAUS AHEAPS RATPA.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis A_SHIFT : GzCallAU.GZA_APRES_SHIFT apresS.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_STKSH : GzCallAU.GZA_XSYS_OFF_STKSH sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_BELOW : GzCallAU.GZA_XSYS_BELOW sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis LP_APRES : GzCallAU.GZA_LOCPIN_APRES psegsAUS apresS RATPA LOCPS.
  Hypothesis LP_XSYS : GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis E_ZAPART : GzCallAU.GZA_ERRNO_ZAPART errno_addrA RATPA.
  Hypothesis A_POS : GzCallAU.GZA_AHEAP_POS AHEAPS.
  Hypothesis A_OFFSH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.
  Hypothesis A_OFFX : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_OFFLOC : GzCallAU.GZA_AHEAP_OFF_LOCALE AHEAPS RATPA LOCPS.
  Hypothesis A_IDEQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
  Hypothesis A_IMG : GzCallAU.GZA_AHEAP_ABOVE_IMG AddrAUS.img_hi AHEAPS.
  Hypothesis FDK : GzStateKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzStateKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
  

  Hypothesis H_SYSWF : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.
   
  Hypothesis HDEPTHS : 0 <= DEFL_DEPTH_A /\ DEFL_DEPTH_A mod 16 = 0
    /\ 0 <= TMALLOC_DEPTH_A /\ TMALLOC_DEPTH_A mod 16 = 0 /\ 0 <= FREE_DEPTH_A /\ FREE_DEPTH_A mod 16 = 0
    /\ 0 <= TSWRITE_DEPTH_A /\ TSWRITE_DEPTH_A mod 16 = 0 /\ 0 < GZERROR_DEPTH_A /\ GZERROR_DEPTH_A mod 16 = 0
    /\ 0 <= MEMSET_DEPTH_A /\ MEMSET_DEPTH_A mod 16 = 0 /\ 0 <= MEMCPY_DEPTH_A /\ MEMCPY_DEPTH_A mod 16 = 0
    /\ 0 <= STRERR_DEPTH_A /\ STRERR_DEPTH_A mod 16 = 0 /\ 0 <= ERRNO_DEPTH_A /\ ERRNO_DEPTH_A mod 16 = 0
    /\ 0 <= GZVACATE_DEPTH_A /\ GZVACATE_DEPTH_A mod 16 = 0 /\ 0 <= AMEMMOVE_DEPTH_A /\ AMEMMOVE_DEPTH_A mod 16 = 0
    /\ 0 <= ICVSN_DEPTH_A /\ ICVSN_DEPTH_A mod 16 = 0.
  

  Hypothesis H_SSPC :
    (forall (LBs : list ablock) (sp a : Z),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard <= a
         < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard + 8 ->
       aclientS LBs sp a /\ ~ xsysA (Z_to_bv 64 RATPA) a)
    /\ (forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (i : Z),
       AHEAPS L RNG s LBs m ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp <= i
         < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp + 8 ->
       m (Mem.wa i) = None).
   
  Hypothesis H_AHEAP_AI : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem),
    AHEAPS L RNG s LBs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG s LBs m.
  

  Hypothesis H_HEAPRD : AMallocTail.ablock_tail8 AI.
  

  Hypothesis A_NONCL : GzRclientLawsAU.GZA_APRES_NONCLIENT apresS aclientS.

   
   
   
  

  Lemma gzv_args_vp_keepA : forall (m m' : mem) (L L' : N -> option ablk3) (p : Z) (g g' : gzst) (LBs : list ablock)
      (sp tp : word) (slots : list word) (args : list pargA),
    args_vpA m L p g LBs sp tp slots args ->
    Mem.mem_inv psegsAUS m -> Mem.mem_inv psegsAUS m' ->
    (forall x, 0 <= x < 2 ^ 64 -> aclientS LBs (bv_unsigned sp) x -> ~ xsysA tp x -> ~ gzfpA L p g x ->
       m' (Mem.wa x) = m (Mem.wa x)) ->
    (forall x, gzv_args_regA slots args x -> Mem.mrd psegsAUS m' (Mem.wa x) <> None) ->
    (forall x, gzv_args_regA slots args x -> ~ gzfpA L' p g' x) ->
    args_vpA m' L' p g' LBs sp tp slots args.
  Proof.
    intros m m' L L' p g g' LBs sp tp slots args HV MI MI' KC KR KF.
    revert slots HV KR KF.
    induction args as [| a args' IH]; intros slots HV KR KF; [destruct slots; exact I |].
    destruct slots as [| w slots']; [destruct HV |].
    cbn [GzVprintfSAU.args_vpA] in HV |- *. destruct HV as (HA & HT).
    split.
    2: { apply IH; [exact HT | |].
         - intros x Hx. apply KR. cbn [gzv_args_regA]. destruct a; cbn; first [right; exact Hx | exact Hx].
         - intros x Hx. apply KF. cbn [gzv_args_regA]. destruct a; cbn; first [right; exact Hx | exact Hx]. }
    unfold GzVprintfSAU.arg_vpA in HA |- *.
    destruct a; try exact HA.
    cbv beta iota in HA |- *.
    lazymatch type of HA with
    | context [F_fmt_fp_lib.zb ?s0] => rename s0 into s
    end.
    destruct HA as (slack & HB & HF & HK8 & HS0 & H47 & HTOP & HNF & HKEPT).
    pose proof (bv_unsigned_in_range 64 w) as WR. unfold bv_modulus in WR. change (2 ^ Z.of_N 64) with (2 ^ 64) in WR.
    assert (ZL : Z.of_nat (length (F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0])) = Prelim.zlength s + 1).
    { rewrite app_length, F_fmt_fp_lib.zb_length. unfold Prelim.zlength. cbn [length]. lia. }
    assert (K80 : 0 <= (- (bv_unsigned w + Prelim.zlength s + 1)) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
    assert (ZS : 0 <= Prelim.zlength slack) by (unfold Prelim.zlength; lia).
    assert (ZS0 : 0 <= Prelim.zlength s) by (unfold Prelim.zlength; lia).
     
    replace (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack) with ((F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]) ++ slack) in HB
      by (rewrite <- app_assoc; reflexivity).
    apply bytes_at_app in HB. destruct HB as (B1 & _).
     
    assert (RD : forall i, (i < Z.to_nat ((- (bv_unsigned w + Prelim.zlength s + 1)) mod 8))%nat ->
              Mem.mrd psegsAUS m' (Mem.wa (bv_unsigned w + Prelim.zlength s + 1 + Z.of_nat i)) <> None).
    { intros i Hi. apply KR. cbn [gzv_args_regA]. left. unfold gzv_s_regA. lia. }
    destruct (gzv_reads_existA m' (Z.to_nat ((- (bv_unsigned w + Prelim.zlength s + 1)) mod 8))
                (bv_unsigned w + Prelim.zlength s + 1) ltac:(lia) ltac:(lia) RD) as (sl' & SL & SB).
    exists sl'.
    assert (ZL' : Prelim.zlength sl' = (- (bv_unsigned w + Prelim.zlength s + 1)) mod 8).
    { change (Prelim.zlength sl') with (Z.of_nat (length sl')). rewrite SL. apply Z2Nat.id. lia. }
    split.
    { replace (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: sl') with ((F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]) ++ sl')
        by (rewrite <- app_assoc; reflexivity).
      apply bytes_at_app. split.
      - destruct B1 as (b0 & b1 & bi). split; [exact b0 |]. split; [exact b1 |].
        intros i Hi. rewrite <- (bi i Hi).
        assert (XI : bv_unsigned w <= bv_unsigned w + Z.of_nat i < bv_unsigned w + (Prelim.zlength s + 1)).
        { rewrite <- ZL. lia. }
        destruct HKEPT as [(_ & [KRO | KK]) | (_ & KK)].
        + destruct (KRO (bv_unsigned w + Z.of_nat i) XI) as [(AC & NX) | RO].
          * unfold Mem.mrd.
            rewrite (KC (bv_unsigned w + Z.of_nat i) ltac:(lia) AC NX ltac:(apply HNF; lia)). reflexivity.
          * exact (gzv_mrd_roA m m' _ MI MI' RO).
        + destruct (KK (bv_unsigned w + Z.of_nat i) XI) as (AC & NX).
          unfold Mem.mrd.
          rewrite (KC (bv_unsigned w + Z.of_nat i) ltac:(lia) AC NX ltac:(apply HNF; lia)). reflexivity.
        + destruct (KK (bv_unsigned w + Z.of_nat i) XI) as (AC & NX).
          unfold Mem.mrd.
          rewrite (KC (bv_unsigned w + Z.of_nat i) ltac:(lia) AC NX ltac:(apply HNF; lia)). reflexivity.
      - rewrite ZL. replace (bv_unsigned w + (Prelim.zlength s + 1)) with (bv_unsigned w + Prelim.zlength s + 1)
          by lia. exact SB. }
    split; [exact HF |].
    split; [lia |].
    split; [exact HS0 |].
    split; [lia |].
    split; [destruct HTOP as [HT1 | HT1]; [left; lia | right; exact HT1] |].
    split; [intros x Hx; apply KF; cbn [gzv_args_regA]; left; unfold gzv_s_regA; lia |].
    exact HKEPT.
  Qed.

   
  Lemma gzv_args_vp_keep2A : forall (m m' : mem) (L L' : N -> option ablk3) (p : Z) (g g' : gzst) (LBs : list ablock)
      (sp tp : word) (slots : list word) (args : list pargA),
    args_vpA m L p g LBs sp tp slots args ->
    Mem.mem_inv psegsAUS m -> Mem.mem_inv psegsAUS m' ->
    (forall x, gzv_args_regA slots args x -> 0 <= x < 2 ^ 64 -> aclientS LBs (bv_unsigned sp) x -> ~ xsysA tp x ->
       ~ gzfpA L p g x -> m' (Mem.wa x) = m (Mem.wa x)) ->
    (forall x, gzv_args_regA slots args x -> Mem.mrd psegsAUS m' (Mem.wa x) <> None) ->
    (forall x, gzv_args_regA slots args x -> ~ gzfpA L' p g' x) ->
    args_vpA m' L' p g' LBs sp tp slots args.
  Proof.
    intros m m' L L' p g g' LBs sp tp slots args HV MI MI' KC KR KF.
    revert slots HV KC KR KF.
    induction args as [| a args' IH]; intros slots HV KC KR KF; [destruct slots; exact I |].
    destruct slots as [| w slots']; [destruct HV |].
    cbn [GzVprintfSAU.args_vpA] in HV |- *. destruct HV as (HA & HT).
    split.
    2: { apply IH; [exact HT | | |].
         - intros x Hx. apply KC. cbn [gzv_args_regA]. destruct a; cbn; first [right; exact Hx | exact Hx].
         - intros x Hx. apply KR. cbn [gzv_args_regA]. destruct a; cbn; first [right; exact Hx | exact Hx].
         - intros x Hx. apply KF. cbn [gzv_args_regA]. destruct a; cbn; first [right; exact Hx | exact Hx]. }
    unfold GzVprintfSAU.arg_vpA in HA |- *.
    destruct a; try exact HA.
    cbv beta iota in HA |- *.
    lazymatch type of HA with
    | context [F_fmt_fp_lib.zb ?s0] => rename s0 into s
    end.
    destruct HA as (slack & HB & HF & HK8 & HS0 & H47 & HTOP & HNF & HKEPT).
    pose proof (bv_unsigned_in_range 64 w) as WR. unfold bv_modulus in WR. change (2 ^ Z.of_N 64) with (2 ^ 64) in WR.
    assert (ZL : Z.of_nat (length (F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0])) = Prelim.zlength s + 1).
    { rewrite app_length, F_fmt_fp_lib.zb_length. unfold Prelim.zlength. cbn [length]. lia. }
    assert (K80 : 0 <= (- (bv_unsigned w + Prelim.zlength s + 1)) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
    assert (ZS : 0 <= Prelim.zlength slack) by (unfold Prelim.zlength; lia).
    assert (ZS0 : 0 <= Prelim.zlength s) by (unfold Prelim.zlength; lia).
    assert (RG : forall x, bv_unsigned w <= x < bv_unsigned w + (Prelim.zlength s + 1) ->
              gzv_args_regA (w :: slots') (PM.PA_s s :: args') x).
    { intros x Hx. cbn [gzv_args_regA]. left. unfold gzv_s_regA. lia. }
    replace (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack) with ((F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]) ++ slack) in HB
      by (rewrite <- app_assoc; reflexivity).
    apply bytes_at_app in HB. destruct HB as (B1 & _).
    assert (RD : forall i, (i < Z.to_nat ((- (bv_unsigned w + Prelim.zlength s + 1)) mod 8))%nat ->
              Mem.mrd psegsAUS m' (Mem.wa (bv_unsigned w + Prelim.zlength s + 1 + Z.of_nat i)) <> None).
    { intros i Hi. apply KR. cbn [gzv_args_regA]. left. unfold gzv_s_regA. lia. }
    destruct (gzv_reads_existA m' (Z.to_nat ((- (bv_unsigned w + Prelim.zlength s + 1)) mod 8))
                (bv_unsigned w + Prelim.zlength s + 1) ltac:(lia) ltac:(lia) RD) as (sl' & SL & SB).
    exists sl'.
    assert (ZL' : Prelim.zlength sl' = (- (bv_unsigned w + Prelim.zlength s + 1)) mod 8).
    { change (Prelim.zlength sl') with (Z.of_nat (length sl')). rewrite SL. apply Z2Nat.id. lia. }
    split.
    { replace (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: sl') with ((F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]) ++ sl')
        by (rewrite <- app_assoc; reflexivity).
      apply bytes_at_app. split.
      - destruct B1 as (b0 & b1 & bi). split; [exact b0 |]. split; [exact b1 |].
        intros i Hi. rewrite <- (bi i Hi).
        assert (XI : bv_unsigned w <= bv_unsigned w + Z.of_nat i < bv_unsigned w + (Prelim.zlength s + 1)).
        { rewrite <- ZL. lia. }
        destruct HKEPT as [(_ & [KRO | KK]) | (_ & KK)].
        + destruct (KRO (bv_unsigned w + Z.of_nat i) XI) as [(AC & NX) | RO].
          * unfold Mem.mrd.
            rewrite (KC (bv_unsigned w + Z.of_nat i) (RG _ XI) ltac:(lia) AC NX ltac:(apply HNF; lia)). reflexivity.
          * exact (gzv_mrd_roA m m' _ MI MI' RO).
        + destruct (KK (bv_unsigned w + Z.of_nat i) XI) as (AC & NX).
          unfold Mem.mrd.
          rewrite (KC (bv_unsigned w + Z.of_nat i) (RG _ XI) ltac:(lia) AC NX ltac:(apply HNF; lia)). reflexivity.
        + destruct (KK (bv_unsigned w + Z.of_nat i) XI) as (AC & NX).
          unfold Mem.mrd.
          rewrite (KC (bv_unsigned w + Z.of_nat i) (RG _ XI) ltac:(lia) AC NX ltac:(apply HNF; lia)). reflexivity.
      - rewrite ZL. replace (bv_unsigned w + (Prelim.zlength s + 1)) with (bv_unsigned w + Prelim.zlength s + 1)
          by lia. exact SB. }
    split; [exact HF |].
    split; [lia |].
    split; [exact HS0 |].
    split; [lia |].
    split; [destruct HTOP as [HT1 | HT1]; [left; lia | right; exact HT1] |].
    split; [intros x Hx; apply KF; cbn [gzv_args_regA]; left; unfold gzv_s_regA; lia |].
    exact HKEPT.
  Qed.

   
  Lemma gzv_md_fpblkA : forall (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (x : Z),
    GzStateBlkA.blk_isA (Lof d LBL) (gz_self g) p 248 -> GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL ->
    gzfpA (Lof d LBL) p g x ->
    exists k, In (GzCallAU.to_ablockS k) (blocksA LB LBL FK)
      /\ LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
  Proof using.
    intros d LB LBL FK p g x (kS & LkS & AkS & SkS) IH [Hx | (b & k & Hb & _ & Hk & Hr)].
    - destruct IH as (_ & INH & _).
      assert (SIN : In (gz_self g) (gz_blks g))
        by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); left; reflexivity).
      destruct (INH (gz_self g) SIN) as (k' & Lk' & Ik'). rewrite LkS in Lk'. injection Lk' as Ek. subst k'.
      exists kS. split; [| clear - Hx AkS SkS; lia].
      unfold GzCallAU.gz_blocksA. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Ik'.
    - exists k. split; [| exact Hr].
      unfold GzCallAU.gz_blocksA. apply in_or_app; left. apply in_map. apply in_or_app; right.
      exact (LibBlkMapA.bmapA_In _ _ _ _ Hk).
  Qed.

   
  Lemma gzv_md_wfx_monoA : forall (LBs : list ablock) (spk sp : Z) (X X' : Z -> Prop) (W : list (Z * Z)),
    (forall a, X a -> X' a) -> GzDpostSeqAU.gz_wfx_okA LBs spk sp X W -> GzDpostSeqAU.gz_wfx_okA LBs spk sp X' W.
  Proof using.
    intros LBs spk sp X X' W HX. unfold GzDpostSeqAU.gz_wfx_okA. apply Forall_impl.
    intros iv [O | [K O]]; [left; exact O |].
    right. split; [exact K | intros a Ha; exact (HX a (O a Ha))].
  Qed.

   
  Lemma gzv_md_stk_keepA : forall (m m' : mem) (W : list (Z * Z)) (lo hi : Z),
    stk psegsAUS m lo hi -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    (forall x, lo <= x < hi -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W x) ->
    stk psegsAUS m' lo hi.
  Proof using.
    intros m m' W lo hi (S0 & S1 & SH) MU WM OUT. split; [exact S0 |]. split; [exact S1 |].
    intros a Ha. destruct (SH a Ha) as (WV & b & RB). split.
    - apply WM. exact WV.
    - exists b. unfold Mem.mrd in *.
      assert (OW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W (bv_unsigned (Mem.wa a)))
        by (rewrite Mem.wa_unsigned by (clear - S0 S1 Ha; lia); apply OUT; exact Ha).
      rewrite (MU (Mem.wa a) OW). exact RB.
  Qed.

  

  Lemma gzv_md_regs_rdA : forall (ra sp tp a0 a1 a2 : word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint)
      (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B A VA : Z)
      (fmt : list Z) (slots : list word) (args : list pargA) (ps : list (list Z)) (r : Z) (canary : word)
      (st2 : PStateA) (d2 : DSA) (m3 : mem) (LBL2 : list ablk3) (fc2 : bv 32) (RNG2 : footprint) (g3 : gzst),
    preA ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary ->
    call_postA STK sp tp AL RNG LB LBL FK (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d2 LBL2) p g3 a) lo m st2 d2 m3
      LBL2 fc2 B RNG2 ->
    Mem.mem_inv psegsAUS m3 ->
    (forall x, gzv_args_regA slots args x -> ~ gzfpA (Lof d2 LBL2) p g3 x) ->
    forall x, gzv_args_regA slots args x -> Mem.mrd psegsAUS m3 (Mem.wa x) <> None.
  Proof.
    intros ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary st2 d2 m3 LBL2 fc2
      RNG2 g3 HPRE CPF MI3 ARGF3.
    pose proof HPRE as HPRE0. unfold GzVprintfPhasesAU.gzv_preA in HPRE0.
    destruct HPRE0 as (_ & _ & _ & _ & _ & _ & _ & _ & CP0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ARG & _).
    pose proof CP0 as [(P1e & _) (X1e & _)].
    pose proof CPF as ((_ & _ & _ & _ & AH3 & _ & APF & _ & _ & _ & KPF & _) & _).
    clear HPRE.
    revert slots ARG ARGF3.
    induction args as [| a args' IH]; intros slots ARG ARGF3 x Hx; [destruct slots; destruct Hx |].
    destruct slots as [| w slots']; [destruct Hx |].
    cbn [GzVprintfSAU.args_vpA] in ARG. destruct ARG as (HA & HT).
    assert (ARGT : forall y, gzv_args_regA slots' args' y -> ~ gzfpA (Lof d2 LBL2) p g3 y).
    { intros y Hy. apply ARGF3. cbn [gzv_args_regA]. destruct a; cbn; first [right; exact Hy | exact Hy]. }
    destruct a; cbn [gzv_args_regA] in Hx; try exact (IH slots' HT ARGT x Hx).
    destruct Hx as [Hs | Hx]; [| exact (IH slots' HT ARGT x Hx)].
    unfold GzVprintfSAU.arg_vpA in HA. cbv beta iota in HA.
    lazymatch type of HA with
    | context [F_fmt_fp_lib.zb ?s0] => rename s0 into s
    end.
    destruct HA as (slack & HB & HF & HK8 & HS0 & H47 & HTOP & HNF & HKEPT).
    unfold gzv_s_regA in Hs.
    assert (ZS0 : 0 <= Prelim.zlength s) by (unfold Prelim.zlength; lia).
    assert (K80 : 0 <= (- (bv_unsigned w + Prelim.zlength s + 1)) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
    assert (ZL : Z.of_nat (length (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack))
                 = Prelim.zlength s + 1 + Prelim.zlength slack).
    { rewrite app_length, F_fmt_fp_lib.zb_length. cbn [length]. unfold Prelim.zlength. lia. }
     
    assert (RDM : forall y, bv_unsigned w <= y < bv_unsigned w + Prelim.zlength s + 1 + Prelim.zlength slack ->
                    Mem.mrd psegsAUS m (Mem.wa y) <> None).
    { intros y Hy. destruct HB as (B0 & B1 & B2).
      replace y with (bv_unsigned w + Z.of_nat (Z.to_nat (y - bv_unsigned w))) by lia.
      rewrite (B2 (Z.to_nat (y - bv_unsigned w)) ltac:(lia)).
      intro E. apply nth_error_None in E. lia. }
     
    assert (NF3 : forall y, bv_unsigned w <= y
                    < bv_unsigned w + Prelim.zlength s + 1 + (- (bv_unsigned w + Prelim.zlength s + 1)) mod 8 ->
                    ~ gzfpA (Lof d2 LBL2) p g3 y).
    { intros y Hy. apply ARGF3. cbn [gzv_args_regA]. left. unfold gzv_s_regA. exact Hy. }
    destruct HKEPT as [(GL & _) | (HP & _)].
    -  
      destruct GL as (P0 & k0 & IR & _ & GP0 & GP1).
      pose proof (gzv_pad8_monoA (bv_unsigned w + Prelim.zlength s + 1) (P0 + k0) ltac:(lia)) as MONO.
      pose proof (gzv_glob_slack_romA P0 k0 x IR ltac:(lia)) as ROMx.
      unfold Mem.mrd. destruct (m3 (Mem.wa x)); [discriminate | exact ROMx].
    -  
      destruct HP as (k & INk & HK0 & HK1).
       
      assert (KB : forall y, LibBlkMapA.ab3_addr k <= y < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
                     bv_unsigned w <= y
                       < bv_unsigned w + Prelim.zlength s + 1 + (- (bv_unsigned w + Prelim.zlength s + 1)) mod 8 ->
                     m3 (Mem.wa y) = m (Mem.wa y)).
      { intros y Hb Hr.
        refine (proj1 (C_APRES _ _ _ m m3 y APF _ (C_HEAP _ _ y k INk Hb) _)).
        - lia.
        - intros [[H | H] | H].
          + exact (HNF y ltac:(lia) H).
          + exact (NF3 y Hr H).
          + rewrite X1e in H. exact (A_OFFX _ _ _ _ _ _ y P1e INk Hb H). }
      destruct (Z_lt_le_dec x (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)) as [XIN | XOUT].
      +  
        assert (E : Mem.mrd psegsAUS m3 (Mem.wa x) = Mem.mrd psegsAUS m (Mem.wa x))
          by (unfold Mem.mrd; rewrite (KB x ltac:(lia) Hs); reflexivity).
        rewrite E. apply RDM. lia.
      +  
        assert (IN3 : In (GzCallAU.to_ablockS k) (blocksA LB LBL2 FK)).
        { unfold GzCallAU.gz_blocksA in INk |- *.
          apply in_app_or in INk as [INk | INk]; [| apply in_or_app; right; exact INk].
          apply in_map_iff in INk as (k' & Ek & Ik').
          apply in_app_or in Ik' as [Ik' | Ik'].
          - apply in_or_app; left. rewrite <- Ek. apply in_map. apply in_or_app; left. exact Ik'.
          - destruct (KPF k' Ik') as [I2 | WH].
            + apply in_or_app; left. rewrite <- Ek. apply in_map. apply in_or_app; right. exact I2.
            + exfalso.
              assert (Ekk : k' = k).
              { destruct k' as [[q1 b1] n1], k as [[q2 b2] n2]. unfold GzCallAU.to_ablockS in Ek. cbn in Ek.
                injection Ek; intros; subst; reflexivity. }
              subst k'.
              destruct (WH (bv_unsigned w) ltac:(lia)) as [H | H].
              * exact (HNF (bv_unsigned w) ltac:(lia) H).
              * exact (NF3 (bv_unsigned w) ltac:(lia) H). }
        pose proof (H_HEAPRD AL RNG2 (ModelA.psa_m st2) (blocksA LB LBL2 FK) m3 (fst (fst k)) (snd (fst k)) (snd k)
                      (H_AHEAP_AI _ _ _ _ _ AH3) IN3) as (bs & TB & TL & _).
        change (snd (fst k)) with (LibBlkMapA.ab3_addr k) in TB, TL.
        change (snd k) with (LibBlkMapA.ab3_size k) in TB, TL.
        change (bytes_at psegsAUS m3 (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) bs) in TB.
        pose proof (gzv_pad8_monoA (bv_unsigned w + Prelim.zlength s + 1)
                      (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ltac:(lia)) as MONO.
        destruct TB as (T0 & T1 & T2).
        replace x with ((LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
                        + Z.of_nat (Z.to_nat (x - (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)))) by lia.
        rewrite (T2 (Z.to_nat (x - (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k))) ltac:(lia)).
        intro E. apply nth_error_None in E. lia.
  Qed.

   
   
   
  Lemma gzv_mid_stepA : forall (before after : gzst -> Prop) (ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list pargA)
      (ps : list (list Z)) (r : Z) (canary : word)
      (T1 : Z) (m1 : mem) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32) (RNG1 : footprint)
      (W1 W2 : list (Z * Z)) (m1' m2 m3 : mem) (Dc Tc T2 : Z) (Xk : Z -> Prop)
      (st2 : PStateA) (d2 : DSA) (LBL2 : list ablk3) (fc2 : bv 32) (RNG2 : footprint) (g3 : gzst),
    preA ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary ->
    midA before ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt slots args r
      T1 m1 st1 d1 LBL1 g1 fc1 RNG1 ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W1 m1 m1' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m1 m1' ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL1 FK) (bv_unsigned sp - 128) (bv_unsigned sp) (gzfpA (Lof d1 LBL1) p g1) W1 ->
    (forall x, lo <= x < 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W1 x) ->
     
    0 < Dc -> 128 + Dc <= STK -> Dc mod 8 = 0 ->
    call_postA Dc (Z_to_bv 64 (bv_unsigned sp - 128)) tp AL RNG1 LB LBL1 FK Xk lo m1' st2 d2 m2 LBL2 fc2 B RNG2 ->
    (forall a, Xk a -> gzfpA (Lof d1 LBL1) p g1 a) ->
    GzCallAU.gz_bkeepA d1 d2 LBL1 (gzfpA (Lof d1 LBL1) p g1) -> GzCallAU.gz_lkeepA d1 d2 LBL1 LBL2 ->
    GzVprintfStepAU.gzv_oldkeepA d1 d2 ->
    DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
    DState.d_alloc_n d1 <= DState.d_alloc_n d2 <= DState.d_alloc_n d1 + Tc -> 0 <= T2 -> Tc + T2 <= T1 ->
    

    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W2 m2 m3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m2 m3 ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL2 FK) (bv_unsigned sp - 128) (bv_unsigned sp)
      (fun a => gzfpA (Lof d1 LBL1) p g1 a /\ gzfpA (Lof d2 LBL2) p g3 a) W2 ->
    (forall x, lo <= x < 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W2 x) ->
    Mem.mem_inv psegsAUS m3 ->
    

    whandleA m3 d2 LBL2 p g3 -> after g3 ->
    (forall a, gzfpA (Lof d2 LBL2) p g3 a ->
       gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d1 LBL1) p g1 a \/ ~ aclientS (blocksA LB LBL FK) (bv_unsigned sp) a) ->
    gz_pos g3 + gz_skip g3 + gz_have g3 + r <= GZ_OFF_MAX ->
    (forall x, gzv_args_regA slots args x -> ~ gzfpA (Lof d2 LBL2) p g3 x) ->
    midA after ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt slots args r
      T2 m3 st2 d2 LBL2 g3 fc2 RNG2.
  Proof using A_IDEQ A_IMG A_LIST A_MONO A_NONCL A_OFFLOC A_OFFSH A_OFFX A_SHIFT A_TRANS C_ABOVE C_APRES
              C_HEAP C_STKSH E_ZAPART HDEPTHS H_AHEAP_AI H_HEAPRD H_SSPC L1 L3 LP_APRES LP_XSYS N_ERRNO
              N_SYS W_AHEAP W_APRES W_ERRNO W_GLOB W_RAUXV W_RT W_SCHED W_STKSH W_SYS X_BELOW X_STKSH.
    intros before after ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g lo B A VA fmt
      slots args ps r canary T1 m1 st1 d1 LBL1 g1 fc1 RNG1 W1 W2 m1' m2 m3 Dc Tc T2 Xk st2 d2 LBL2 fc2 RNG2 g3
      HPRE HMID MU1 WM1 WF1 OUT1 HD0 HDS HD8 CPK XK BKk LKk OKk SCHk CFGk ALk T20 TT MU2 WM2 WF2 OUT2 MI3
      WH3 SZ3 FP3 POS3 ARGF3.
    pose proof HPRE as HPRE0. unfold GzVprintfPhasesAU.gzv_preA in HPRE0.
    destruct HPRE0 as (SHZ & Ha0 & Hp & Ha1 & Ha2 & AH0 & SZB & LP0 & CP0 & FB & FC & A64 & ASP & AROM & AGL & AFP
                       & VAA & VSP & VTOP & V47 & VX & ARG & FOK0 & POS & SSP & SOUT).
    pose proof CP0 as [(_ & LR0 & _ & _ & _ & _ & _ & _ & _ & MI0 & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDS0 & _) & _)].
    pose proof HMID as HMID0. unfold GzipPrintfHeadStateAU.state in HMID0. cbv zeta in HMID0.
    destruct HMID0 as ((j & FRm) & STK1 & WH1 & SZ1 & CPO1 & BK1 & LK1 & SCH1 & CFG1 & CPR1 & LP1 & FB1 & VA1 & ARG1
                       & CAN1 & POS1 & FPC1 & ALC1 & BLK1).
    pose proof CPR1 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & ST1 & LD).
    unfold GzCallAU.GZA_PAGE in P9.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN in AR.
    pose proof (bv_unsigned_in_range _ sp) as RSP. unfold bv_modulus in RSP. change (2 ^ Z.of_N 64) with (2 ^ 64) in RSP.
    assert (SPB : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 128)) = bv_unsigned sp - 128).
    { change (Z_to_bv 64 (bv_unsigned sp - 128)) with (Mem.wa (bv_unsigned sp - 128)). apply Mem.wa_unsigned. lia. }
     
    pose proof WH1 as (MD1 & REP1 & HV1 & WI1 & IH1).
    pose proof REP1 as (pa & ma & ia & oa & nx & stx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & BS1 & _).
    assert (FP1B : forall x, gzfpA (Lof d1 LBL1) p g1 x -> x < ATOP).
    { intros x Hx. destruct (gzv_md_fpblkA d1 LB LBL1 FK p g1 x BS1 IH1 Hx) as (k & INK & Hk).
      pose proof (L3 _ _ _ _ _ _ P1 INK) as (_ & _ & KB).
      change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in KB. lia. }
    assert (XB : forall x, xsysA tp x -> x < ATOP).
    { intros x Hx. rewrite X1 in Hx. exact (X_BELOW x Hx). }
     
    assert (CS : Z.of_nat (cells_size [CB 24%nat j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3;
                                       C8 s2; C8 s1; C8 s0; C8 ra]) = 128) by reflexivity.
    assert (FR1' : rw_cells psegsAUS m1' (bv_unsigned sp - 128)
                     [CB 24%nat j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
                      C8 ra]).
    { apply (GzVprintfKitAU.gzv_rw_cells_agreeA psegsAUS m1 m1' _ _ FRm). intros i Hi. rewrite CS in Hi.
      apply MU1. rewrite Mem.wa_unsigned by lia. apply OUT1. lia. }
    pose proof CPK as ((FPKk & MIk & STKk & RXk & AHk & LRk & APk & SCk & ECk & SRk & KPk & RTk & GLk & SZk & SWk)
                       & XPk & NDk & IDSk).
    assert (FR2 : rw_cells psegsAUS m2 (bv_unsigned sp - 128)
                    [CB 24%nat j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
                     C8 ra]).
    { apply (GzVprintfKitAU.gzv_rw_cells_agreeA psegsAUS m1' m2 _ _ FR1'). intros i Hi. rewrite CS in Hi.
      refine (proj1 (C_APRES _ _ _ m1' m2 (bv_unsigned sp - 128 + i) APk ltac:(lia) _ _)).
      - apply C_ABOVE; [rewrite USK; lia | lia].
      - intros [HXk | HXs]; [pose proof (FP1B _ (XK _ HXk)); lia | pose proof (XB _ HXs); lia]. }
    assert (FR3 : rw_cells psegsAUS m3 (bv_unsigned sp - 128)
                    [CB 24%nat j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
                     C8 ra]).
    { apply (GzVprintfKitAU.gzv_rw_cells_agreeA psegsAUS m2 m3 _ _ FR2). intros i Hi. rewrite CS in Hi.
      apply MU2. rewrite Mem.wa_unsigned by lia. apply OUT2. lia. }
     
    assert (STK2 : stk psegsAUS m2 lo (bv_unsigned sp - 128)) by (rewrite <- USK; exact STKk).
    assert (STK3 : stk psegsAUS m3 lo (bv_unsigned sp - 128)).
    { apply (gzv_md_stk_keepA m2 m3 W2 lo (bv_unsigned sp - 128) STK2 MU2 WM2). intros x Hx. apply OUT2. lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_of_rw_cells psegsAUS m3 _ _ FR3) as STF3.
    rewrite CS in STF3. replace (bv_unsigned sp - 128 + 128) with (bv_unsigned sp) in STF3 by lia.
     
    assert (WF2' : GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL2 FK) (bv_unsigned sp - 128) (bv_unsigned sp)
                     (gzfpA (Lof d1 LBL1) p g1) W2)
      by exact (gzv_md_wfx_monoA _ _ _ _ _ W2 (fun a Ha => proj1 Ha) WF2).
    assert (XSH : forall a, bv_unsigned sp - STK <= a < bv_unsigned sp ->
                    ~ Xk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)).
    { intros a Ha HX. pose proof (XK _ HX) as HF.
      destruct (gzv_md_fpblkA d1 LB LBL1 FK p g1 _ BS1 IH1 HF) as (k & INK & Hk).
      exact (A_OFFSH _ _ _ _ _ k a P1 INK ltac:(lia) Hk). }
    assert (CPt : call_postA STK sp tp AL RNG1 LB LBL1 FK (gzfpA (Lof d1 LBL1) p g1) lo m1 st2 d2 m3 LBL2 fc2 B RNG2).
    { eapply GzVprintfStepAU.gzv_callee_postA.
      all: try first [exact L1 | exact L3 | exact W_AHEAP | exact W_RAUXV | exact W_SCHED | exact W_SYS | exact W_ERRNO
                     | exact W_RT | exact W_GLOB | exact W_STKSH | exact W_APRES | exact A_TRANS | exact A_SHIFT
                     | exact C_APRES | exact C_STKSH | exact X_STKSH].
      all: [> exact CPR1 | exact HD0 | exact HDS | exact HD8 | exact MU1 | exact WM1 | exact WF1 | exact CPK
            | exact MU2 | exact WM2 | exact WF2' | exact MI3 | exact STF3 | intros a Ha; left; exact (XK a Ha)
            | exact XSH ]. }
     
    assert (FOLD : call_postA STK sp tp AL RNG LB LBL FK
                     (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d2 LBL2) p g3 a) lo m st2 d2 m3 LBL2 fc2 B RNG2
                   /\ GzCallAU.gz_bkeepA d d2 LBL (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d2 LBL2) p g3 a)
                   /\ GzCallAU.gz_lkeepA d d2 LBL LBL2).
    { eapply GzVprintfStepAU.gzv_post_foldA.
      all: try first [exact A_TRANS | exact A_MONO | exact A_LIST | exact C_HEAP | exact A_IDEQ | exact A_NONCL].
      all: [> exact CPO1 | exact BK1 | exact LK1 | exact FPC1 | exact ALC1 | exact IDS0 | exact LR0 | exact CPt
            | exact BKk | exact LKk | exact OKk | intros a Ha; left; exact Ha ]. }
    destruct FOLD as (CPF & BKF & LKF).
     
    assert (NXT : call_preA STK T2 AL RNG2 m3 st2 d2 LB LBL2 FK ra sp tp fc2 lo B
                  /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m3 tp).
    { pose proof (@GzDpostSeqAU.gz_call_pre_nextA) as PN. unfold GzDpostSeqAU.gz_call_pre_nextA_stmt in PN.
      eapply PN; clear PN.
      all: try first [exact L1 | exact N_SYS | exact N_ERRNO | exact LP_APRES | exact LP_XSYS | exact E_ZAPART].
      all: [> exact (proj1 (proj2 GzVprintfKitAU.gzv_img_boundsA))
            | exact (proj1 (proj2 (proj2 GzVprintfKitAU.gzv_img_boundsA)))
            | exact CPR1 | exact LP1 | exact CPt
            | intros a Hl Hf; destruct (gzv_md_fpblkA d1 LB LBL1 FK p g1 a BS1 IH1 Hf) as (k & INK & Hk);
              rewrite X1 in Hl; exact (A_OFFLOC _ _ _ _ _ _ a P1 INK Hk Hl)
            | lia | exact X3 | exact SCHk | exact CFGk | lia | lia ]. }
     
    assert (FB3 : bytes_at psegsAUS m3 A (F_fmt_fp_lib.zb fmt ++ [Z_to_bv 8 0])).
    { apply (GzVprintfKitAU.gzv_fmt_keepA m1 m3 A _ FB1 P10 MI3).
      - assert (IL : AddrAUS.img_lo <= 65536) by (apply Z.leb_le; vm_compute; reflexivity). lia.
      - 

        destruct AGL as (P0 & k0 & IR & NR & HP0 & HP1).
        assert (ROWS : forallb (fun gr => ((AddrAUS.d_switch__table__dsl_op_name <=? fst gr)
                                           && (fst gr <? AddrAUS.d__ZTVN9libunwind12UnwindCursorINS_17LocalAddressSpaceENS_15Registers_riscvEEE)
                                           || (fst gr + snd gr <=? AddrAUS.seg2_lo))
                                          || (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_iface.STATIC_SPLIT <=? fst gr))
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A = true)
          by (vm_compute; reflexivity).
        rewrite forallb_forall in ROWS. specialize (ROWS (P0, k0) IR). cbn [fst snd] in ROWS.
        rewrite app_length, F_fmt_fp_lib.zb_length. cbn [length].
        unfold Prelim.zlength in ASP, HP1.
        apply orb_true_iff in ROWS as [ROWS | ROWS].
        + apply orb_true_iff in ROWS as [ROWS | ROWS].
          * exfalso. apply NR. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.relro_globA.
            apply andb_true_iff in ROWS as [R1 R2]. apply Z.leb_le in R1. apply Z.ltb_lt in R2. split; assumption.
          * apply Z.leb_le in ROWS. lia.
        + apply Z.leb_le in ROWS. exfalso. lia. }
     
    pose proof CPt as ((_ & _ & _ & _ & AHt & _ & APt & _) & _).
    assert (VA3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_pop_arg.va_area m3 VA slots).
    { eapply GzVprintfKitAU.gzv_va_keepA; [exact C_APRES | exact APt | exact VA1 |].
      intros x Hx. unfold Prelim.zlength in V47. split.
      - apply C_ABOVE; lia.
      - intros [HF | HS]; [pose proof (FP1B x HF); lia | pose proof (XB x HS); lia]. }
    assert (SGI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard + 8 <= AddrAUS.img_hi)
      by (apply Z.leb_le; vm_compute; reflexivity).
    destruct CAN1 as (cn & SS1).
    assert (CAN3 : exists canary' : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.StdioFiles.ssp_cells m3 canary').
    { exists cn. eapply GzVprintfKitAU.gzv_ssp_keepA;
        [exact C_APRES | exact H_SSPC | exact P1 | exact AHt | exact APt | exact X1 | | exact SS1].
      intros a Ha Hf. destruct (gzv_md_fpblkA d1 LB LBL1 FK p g1 a BS1 IH1 Hf) as (k & INK & Hk).
      pose proof (A_IMG _ _ _ _ _ _ P1 INK) as HI. change (AddrAUS.img_hi <= LibBlkMapA.ab3_addr k) in HI. lia. }
     
    pose proof WH3 as (MD3 & REP3 & _).
    assert (BLK3 : GzHandleSAU.gz_blkA m3 p) by exact (GzVprintfKitAU.gzv_blk_ofA gz_defrep gz_infrep m3 _ p g3 REP3).
     
    pose proof CPF as ((_ & _ & _ & _ & _ & _ & APF & _) & _).
    assert (KC2 : forall x, gzv_args_regA slots args x -> 0 <= x < 2 ^ 64 ->
                    aclientS (blocksA LB LBL FK) (bv_unsigned sp) x -> ~ xsysA tp x -> ~ gzfpA (Lof d LBL) p g x ->
                    m3 (Mem.wa x) = m (Mem.wa x)).
    { intros x Hreg Hr CL NXs NF. refine (proj1 (C_APRES _ _ _ m m3 x APF Hr CL _)).
      intros [[H | H] | H]; [exact (NF H) | exact (ARGF3 x Hreg H) | exact (NXs H)]. }
    assert (ARG3 : args_vpA m3 (Lof d2 LBL2) p g3 (blocksA LB LBL FK) sp tp slots args).
    { apply (gzv_args_vp_keep2A m m3 (Lof d LBL) (Lof d2 LBL2) p g g3 (blocksA LB LBL FK) sp tp slots args ARG MI0 MI3 KC2);
        [| exact ARGF3].
      exact (gzv_md_regs_rdA ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary
               st2 d2 m3 LBL2 fc2 RNG2 g3 HPRE CPF MI3 ARGF3). }
     
    unfold GzipPrintfHeadStateAU.state. cbv zeta.
    split; [exists j; exact FR3 |].
    split; [exact STK3 |].
    split; [exact WH3 |].
    split; [exact SZ3 |].
    split; [exact CPF |].
    split; [exact BKF |].
    split; [exact LKF |].
    split; [rewrite SCHk; exact SCH1 |].
    split; [rewrite CFGk; exact CFG1 |].
    split; [exact (proj1 NXT) |].
    split; [exact (proj2 NXT) |].
    split; [exact FB3 |].
    split; [exact VA3 |].
    split; [exact ARG3 |].
    split; [exact CAN3 |].
    split; [exact POS3 |].
    split; [intros a Ha; destruct (FP3 a Ha) as [H | [H | H]]; [left; exact H | exact (FPC1 a H) | right; exact H] |].
    split; [lia |].
    exact BLK3.
  Qed.
End GzipPrintfHeadStepAU.
