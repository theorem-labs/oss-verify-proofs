From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout TreeMem BitsLib BuildTreeLib TreesRod BitsModel BitsModel2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel TreesTab RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefSendTree4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrStoredApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_26. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_1w. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_14. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_15. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_17. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_18. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_19. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_20. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_21. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_22. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_23. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_24. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_25.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TrStored6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_5.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Section Asm.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : FrameHeapA.aheap_frame_a AHEAPa CI.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock) (st : AsanCtrl.astate).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 128).
Local Abbreviation TM := (p_strm p + 88).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation FIW := (TfA_1w.FIW F mem0 mem S p PBL sp L LB).
Local Abbreviation fiw_fi := (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB).
Local Abbreviation KR := (TfA_3.KR S sp bufp len last).
Local Abbreviation KRW := (TfA_16.KRW S sp last).
Local Abbreviation LPC := (TfA_16.LPC last).
Local Abbreviation AH := (AHEAPa L RNG st LB).

Hypothesis HSM : stack_malloc_run6aPFk AHEAPa 1.
Hypothesis HFR : fake_release_a AHEAPa.
Hypothesis HAM : asan_memset_run6aFk.
Hypothesis HAC : asan_memcpy_run6aFk.
Hypothesis HBT : build_tree_run6aF AHEAPa GenBitlenModel.bt_safe.
Hypothesis HCB : compress_block_run6aF.
Hypothesis HST : send_tree_run6aF.
Hypothesis HIB : init_block_run6aF.
Hypothesis HTSB : tr_stored_block_run6aF.

(* the callees from the frame (TfA_2) *)
Local Abbreviation call_ibA := (TfA_2.call_ibA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HAM HIB).
Local Abbreviation call_stA := (TfA_2.call_stA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HST).
Local Abbreviation call_cbA := (TfA_2.call_cbA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HCB).
Local Abbreviation call_tsbA := (TfA_2.call_tsbA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HAC HTSB).
Local Abbreviation call_btA :=
  (TfA_2.call_btA AHEAPa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HSM HFR HAM HBT).

Local Abbreviation pro_A := (TfA_3.pro_A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation hi_runA :=
  (TfA_25.hi_runA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HSM HFR HAM HAC HBT HCB HST
     HIB HTSB).
Local Abbreviation lo_runA :=
  (TfA_25.lo_runA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HAM HAC HCB HIB HTSB).
Local Abbreviation tail_runA := (TfA_25.tail_runA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH).
Local Abbreviation bufp_factsA := (TfA_25.bufp_factsA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation savt_rebaseA := (TfA_25.savt_rebaseA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).

Local Ltac frw a Hr := rewrite (a _) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

Lemma dt_st_eqA : forall X,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_3.dt_st X = (if cs_data_type (ds_strm X) =? 2 then set_strm X (cset_data_type (ds_strm X) (detect_data_type X)) else X).
Proof using . intros X. reflexivity. Qed.

(* the frame's last facts at the end: every saved register back, sp, ra *)
Local Ltac frame_end R regs W1 W2 HRS P1 P2 :=
  destruct HRS as (S8 & S9 & S18 & S19 & S20 & S21 & S22 & S23 & S24 & S25 & S26 & S27);
  apply (frame_fix R regs 1%bv); [rewrite W1, P1; reflexivity|];
  apply (frame_fix R regs 2%bv); [rewrite W2, P2; reflexivity|];
  apply (frame_fix R regs 8%bv); [exact S8|]; apply (frame_fix R regs 9%bv); [exact S9|];
  apply (frame_fix R regs 18%bv); [exact S18|]; apply (frame_fix R regs 19%bv); [exact S19|];
  apply (frame_fix R regs 20%bv); [exact S20|]; apply (frame_fix R regs 21%bv); [exact S21|];
  apply (frame_fix R regs 22%bv); [exact S22|]; apply (frame_fix R regs 23%bv); [exact S23|];
  apply (frame_fix R regs 24%bv); [exact S24|]; apply (frame_fix R regs 25%bv); [exact S25|];
  apply (frame_fix R regs 26%bv); [exact S26|]; apply (frame_fix R regs 27%bv); [exact S27|].

Theorem tr_flush_block_runA : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefFlushBlk11.fb_safe ds buf len last -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.fb_extra6u ds buf len last ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bufp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw last -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A -> AH mem ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_flush_block ds buf len last)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' TM 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_data_type (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_flush_block ds buf len last)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRodA6a.trees_rod_clearA m' /\ AH m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TfA_1.WT S p PBL sp) LB mem m'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAC HAM HBT HCB HFH HFR HH HIB HSM HST HTSB.
  intros regs HS HX P10 P11 P12 P13 P2 P1 P4 HAH0.
  pose proof (tfa_br HH) as HBR0. pose proof HBR0 as (_ & _ & _ & _ & EPBL & _).
  cbv beta delta [fb_safe] in HS. rewrite EPBL in HS. cbv delta [Z_UNKNOWN] in HS.
  destruct HS as (Hlv & Hdt & _ & Hstrm & HS).
  pose proof (tfa_strm HH) as (Cdt0 & Hps0 & Hps1 & HsF & Hsm & HsS & HsP & Hssp & _).
  pose proof (tfa_len HH) as Hln.
  pose proof bufp_factsA as (Hbufp & Hbz & Hbcase).
  pose proof (TfA_1.tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (SH1 & SH2).
  (* the prologue *)
  destruct (pro_A regs ltac:(lia) Hbufp P10 P11 P12 P13 P2 P1) as (R0 & m1 & Hms0 & HF0 & HSV0 & HK0 & Hfr0).
  pose proof HF0 as (_ & _ & _ & _ & _ & HP0 & HG0 & _).
  assert (HAH1 : AH m1).
  { apply (BtA_26.heap_keep AHEAPa CI HFH L RNG st LB mem m1 _ HAH0 HP0 HG0).
    intros r [<-|[]]. exact (TfA_1.own_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH CI). }
  assert (Cdt1 : cell s6a_segs m1 TM 4 (cs_data_type (ds_strm ds))).
  { apply (cell_agree_out s6a_segs _ mem m1 _ 4 _ HP0); [| lia | cbn; lia | exact Cdt0].
    intros x Hx [Hin|[]]. cbn in Hx, Hin. unfold TFB_FRAME6a, BT_FRAME6a in *. lia. }
  assert (P40 : getr R0 4 = zw RATP_A) by (rewrite Hfr0 by reflexivity; exact P4).
  destruct (Z_lt_le_dec 0 (ds_level ds)) as [Cl|Cl].
  - (* level > 0 *)
    rewrite (proj2 (Z.ltb_lt 0 _) Cl) in Hms0, HS, Hstrm. cbv iota beta in HS. cbn [andb] in Hstrm.
    destruct HS as (HLF & HS). cbv zeta in HS.
    destruct HS as (BT1 & BT2 & Hmcl & L1 & L2 & L3 & Hmcd & M1 & M2 & M3 & BT3 & HBD & HOL & HSL & HSTR & HDEC & HTAIL).
    rewrite (wrap64_id (len + _)) in HDEC by lia. rewrite (wrap64_id (len + _)) in HTAIL by lia.
    specialize (HX Cl). cbv beta delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.fb_extra6u Z_UNKNOWN] zeta in HX.
    destruct HX as (U256 & Umb & Ulfc & Udfc & Ubfc).
    pose proof (hi_runA R0 m1 _ _ _ _ _ _ _ _ _ (eq_sym (dt_st_eqA ds)) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                  eq_refl HF0 HAH1 HK0 P40 Cdt1 eq_refl Hdt HLF) as T.
    cbv zeta in T.
    specialize (T BT1 BT2 Hmcl L1 L2 L3 Hmcd M1 M2 M3 BT3 HBD HOL HSL HSTR HDEC U256 Umb Ulfc Udfc Ubfc).
    destruct T as (R6 & m1' & m6 & Hms6 & HF6 & HA6 & HAH6 & HTM6 & HK6 & Hfr6).
    destruct (tail_runA R6 regs m1' m6 _ _ HF6 HAH6 HTM6 (savt_rebaseA m1 m1' regs HSV0 HA6) P1 HK6 HTAIL)
      as (R7 & m7 & Hms7 & HF7 & HAH7 & HTM7 & W1 & W2 & HRS & Hfr7).
    exists R7, m7. split.
    { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms6 | exact Hms7]. }
    split.
    { destruct HF7 as (HB7 & _). rewrite (tfb_eq_raw ds buf len last Cl). cbv delta [Z_UNKNOWN].
      change (BL_CODES - 1) with 18. cbv zeta in HB7. cbv zeta.
      rewrite (wrap64_id (len + _)) by lia. exact HB7. }
    split.
    { rewrite Hstrm. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_3.dt_st_data_type ds) as Edt. rewrite (dt_st_eqA ds) in Edt.
      rewrite Edt in HTM7. exact HTM7. }
    split; [destruct HF7 as (_ & HRC7 & _); exact HRC7|]. split; [exact HAH7|].
    split; [exact (TfA_1.fi_stk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH m1' m7 _ HF7)|].
    split; [exact (TfA_1.fi_keepT F mem0 mem S p PBL sp L LB m1' m7 _ HF7)|].
    frame_end R7 regs W1 W2 HRS P1 P2.
    unfold TFB_CLOB6a. intros r Hr. frw Hfr7 Hr. frw Hfr6 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - (* level <= 0 *)
    rewrite (proj2 (Z.ltb_ge 0 _) Cl) in Hms0, HS, Hstrm. cbv iota beta in HS. cbn [andb] in Hstrm.
    assert (HDEC : match buf with Some _ => sto_ok PBL ds ds buf len last | None => stat_ok PBL ds last end).
    { destruct Hbcase as [[Eb En]|(off & Eb & En)].
      - rewrite (TfA_25.match_noneA buf _ _ Eb). rewrite (TfA_25.match_noneA buf _ _ Eb) in HS. exact (proj1 HS).
      - rewrite (TfA_25.match_someA buf off _ _ Eb). rewrite (TfA_25.match_someA buf off _ _ Eb) in HS. exact (proj1 HS). }
    assert (HTAIL : tail_ok PBL (match buf with
                                 | Some _ => tr_stored_block ds buf len last
                                 | None => compress_block (send_bits ds (Z.shiftl STATIC_TREES 1 + last) 3)
                                             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl
                                 end) last).
    { destruct Hbcase as [[Eb En]|(off & Eb & En)].
      - rewrite (TfA_25.match_noneA buf _ _ Eb). rewrite (TfA_25.match_noneA buf _ _ Eb) in HS. exact (proj2 HS).
      - rewrite (TfA_25.match_someA buf off _ _ Eb). rewrite (TfA_25.match_someA buf off _ _ Eb) in HS. exact (proj2 HS). }
    destruct (lo_runA R0 m1 _ HF0 HAH1 Cdt1 HK0 HDEC) as (R6 & m6 & Hms6 & HF6 & HAH6 & HTM6 & HK6 & Hfr6).
    destruct (tail_runA R6 regs m1 m6 _ _ HF6 HAH6 HTM6 HSV0 P1 HK6 HTAIL)
      as (R7 & m7 & Hms7 & HF7 & HAH7 & HTM7 & W1 & W2 & HRS & Hfr7).
    exists R7, m7. split.
    { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms6 | exact Hms7]. }
    split.
    { destruct HF7 as (HB7 & _). rewrite (tfb_eq_low ds buf len last Cl Hln). cbv zeta in HB7. cbv zeta. exact HB7. }
    split; [rewrite Hstrm; exact HTM7|].
    split; [destruct HF7 as (_ & HRC7 & _); exact HRC7|]. split; [exact HAH7|].
    split; [exact (TfA_1.fi_stk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH m1 m7 _ HF7)|].
    split; [exact (TfA_1.fi_keepT F mem0 mem S p PBL sp L LB m1 m7 _ HF7)|].
    frame_end R7 regs W1 W2 HRS P1 P2.
    unfold TFB_CLOB6a. intros r Hr. frw Hfr7 Hr. frw Hfr6 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.

(* ---------------- the statement ---------------- *)
Section Top.
Hypothesis HBT : build_tree_run6aF AHEAPa GenBitlenModel.bt_safe.
Hypothesis HCB : compress_block_run6aF.
Hypothesis HST : send_tree_run6aF.
Hypothesis HIB : init_block_run6aF.
Hypothesis HTSB : tr_stored_block_run6aF.

Theorem tr_flush_block_run6aF_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.tr_flush_block_run6aF AHEAPa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBSAFE6u.
Proof using HBT HCB HFH HIB HST HTSB.
  unfold tr_flush_block_run6aF.
  intros RNG L st LB F mem0 mem S p PBL ds ra regs sp buf bufp len last MS MC SM FR HL HFS Hret HB HBI HRC [HS HX]
         Hlast Hlen HPBL Hcf Hsrc Hstrm HU P10 P11 P12 P13 P2 P1 HAH Hfk Hsf Hpf Htf Hfkb P4 HlS HlP HlT Hlbk Hrt Hmi Hsb
         HshzS HshzP HamS HamP HrwS HrwP Htab Himg Hstk Hstw HamF Hsp1 Hsp2 HrI HrF HrFs HrS HrSs HwS HrP HwP HrPs Hafk
         HrT HrD HrM HrMs HrB.
  pose (HH := {| tfa_ret := Hret; tfa_L := HL; tfa_FS := HFS; tfa_br := HB; tfa_binv := HBI; tfa_rod := HRC;
                 tfa_last := Hlast; tfa_len := Hlen; tfa_pbl := HPBL; tfa_fr := Hcf; tfa_src := Hsrc; tfa_strm := Hstrm;
                 tfa_ub := HU; tfa_fk := Hfk; tfa_sf := Hsf; tfa_pf := Hpf; tfa_fkb := Hfkb;
                 tfa_tf := Htf; tfa_lbk := Hlbk;
                 tfa_lS := HlS; tfa_lP := HlP; tfa_lT := HlT; tfa_rt := Hrt; tfa_mi := Hmi; tfa_sb := Hsb;
                 tfa_shzS := HshzS; tfa_shzP := HshzP; tfa_amS := HamS; tfa_amP := HamP; tfa_rwS := HrwS; tfa_rwP := HrwP;
                 tfa_tab := Htab; tfa_img := Himg; tfa_stk := Hstk; tfa_stw := Hstw; tfa_amF := HamF; tfa_sp1 := Hsp1;
                 tfa_sp2 := Hsp2; tfa_rI := HrI; tfa_rF := HrF; tfa_rFs := HrFs; tfa_rS := HrS; tfa_rSs := HrSs;
                 tfa_wS := HwS; tfa_rP := HrP; tfa_wP := HwP; tfa_rPs := HrPs; tfa_afk := Hafk; tfa_rT := HrT;
                 tfa_rD := HrD; tfa_rM := HrM; tfa_rMs := HrMs; tfa_rB := HrB |}
          : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB).
  destruct (tr_flush_block_runA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH SM FR MS MC HBT HCB HST HIB
              HTSB regs HS HX P10 P11 P12 P13 P2 P1 P4 HAH)
    as (R & m' & Hms & HB' & Hc & HRC' & HAH' & Hstk' & Hkp & Hfr).
  exists R, m'. unfold A6A_TR_FLUSH_BLOCK.
  replace (zw AddrAU.f__tr_flush_block) with ((waddr! AddrAU.f__tr_flush_block) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HB'|]. split; [exact Hc|]. split; [exact HRC'|]. split; [exact HAH'|].
  split; [exact Hstk'|]. split; [exact Hfr | exact Hkp].
Qed.
End Top.

End Asm.
End FXG.
