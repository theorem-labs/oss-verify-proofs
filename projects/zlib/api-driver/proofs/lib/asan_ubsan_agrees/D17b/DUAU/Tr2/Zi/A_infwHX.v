(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zi/A_infwHX.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (inflate() G6 the header layer, H4,           ): EXT-H, A_infwHJRx.infw_exitHA PROVED, the twin of
   g-residue's A_infwX.infw_exit_ok at hp <> 0, under case R's heap laws (FREL, FFA, FSH). Case R's pieces
   A_infwX1 .. X6 run at the PATCHED memory MP (A_infwHJRp.patchA: the body's exit memory off the final record, the
   entry's on it), where the body's frame and the keep facts have case R's form; their conclusions move to the real
   return memory m2 because the two return memories agree off the final record (A_infwHX2.lv_memEF_pt), so off the
   entry record's ranges: the heap by FSH over those ranges, the frame rule because the final record's J6A footprint lies
   in its DSL footprint (hfpA6_dslA), the image cells and the stack window's shadow because the record is client memory
   above the image. The stream at the return is case R's over M', with the model's result related by brel to the
   head-erased twin's; the record comes back as hrepA (A_infwHX1.hrepA_of6A). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwhookA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts Prog InflateIeq InflateCarrier InflateCarInflate
  InflateResFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwJR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwJRx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflCarU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateArms InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Lv7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbPostA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbPostKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallAh.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePHead InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRe. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHX1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHX2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*                  , text-local as in the placed A twin                          (                   ) *)
#[local] Set Keyed Unification.   (*                   , as in the placed A twin                          (the AU                  sets it #[local]) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0)).

Section XH.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis FREL : FrameA.fake_release_a AHEAPa.
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Hypothesis FSH : A_infwX5.frame_sh_aX AI.

  Theorem infw_exitH_ok : A_infwHJRx.infw_exitHA AI RESV.
  Proof.
    unfold A_infwHJRx.infw_exitHA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv flush inp outp out_cap hp inb z ist hd junk sT S W ans
      PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ
      OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK HPN SQ SAt ASK.
    intros m' F hb stop x' wf rcf M'.
    (* the statement's lets are zeta-reduced by unfold: name them back (w' opaque: only its facts are read) *)
    set (v := A_infwHJRe.infw_cvAh (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush (zs_total_out z) F L
                hp).
    set (c := InflA_CallH.cpA [0; 0; 0; 0] (mkZCall inb out_cap z)).
    set (flagp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F).
    set (pJ := HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush).
    set (w' := InflatePHead.whd (fst x') 0). clearbody w'.
    intros AG GR MI' RT' STK' STZ' FOK HEAP' SHZ SHW C FP HM HBOF HCX HFT HR6 EQL EF BRL LEN LRq SIq HNX HLM FRM GR2
      FKF HHD HRP HREL.
    intros KP0 KP1 HDS FLS MV.
    set (m2 := InflA_Lv7a.lv_memEF M' F (shadow_of F) flagp).
    (* the header id names the record at hp *)
    pose proof HAT as HAT0. unfold head_atA in HAT.
    destruct (Z.eqb_spec (is_head ist) 0) as [E0|HI0]; [exfalso; exact (HPN HAT)|].
    (* the caller's facts *)
    pose proof PRE as (HP0 & _ & HCI & _ & AEF & _ & _ & _ & _ & _ & MI & RT & STK & ATL & HML & LOSP & SPT & SP16 & STZ
                       & _).
    unfold INFW_STACK_A in LOSP, STZ. change (768 + 16384) with 17152 in LOSP, STZ.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof SAt as (ZS & GA & SC & CL & CW & CC & WC & RG & BK & WR & AP & IV & SH).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4 & PV0 & _ & PV64).
    pose proof IV as (S16 & SIMG & S47 & SAM & PIMG & PAM & WIFF & WFACT & _).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in S47, SAM.
    pose proof FOK as (F0 & F64 & FBLK & FLO & FHI).
    pose proof (FFA L RNG (psa_m s) (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) m' 0 F
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0) HEAP' (or_introl eq_refl))
      as (_ & _ & FLB & FLT & _ & _ & FLR1 & _ & _).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F) with flagp in FLB, FLT, FLR1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG (psa_m s) _ m' HEAP')
      as (_ & _ & _ & _ & _ & _ & ALF & AFT).
    pose proof (InflCtx6a.ia_WB _ C) as CWB. unfold v in CWB.
    cbn [A_infwHJRe.infw_cvAh InflCtx6a.ca_WB InflCtx6a.ca_WN] in CWB.
    assert (EKS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ = 11571200) by reflexivity.
    assert (FG : A_infwX1.fgeoA L) by (split; [exact FKA | clear - AFT EKS; lia]).
    assert (XL : A_infwX1.xlayA L (bv_unsigned sp) F flagp).
    { unfold A_infwX1.xlayA. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ALF.
      clear - SP16 LOSP ATL ALo SPL FLO FHI F64 FLR1 ALF. lia. }
    pose proof (IbPostA.sh_rng F) as RF.
    assert (FLagb : AddrAU.img_hi <= flagp < 2 ^ 63)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ALF; clear - FLR1 ALF AFT AHi; lia).
    (* the epilogue's stores *)
    assert (FB : 0 <= F /\ F + 8 <= 2 ^ 64 /\ 0 <= shadow_of F /\ shadow_of F + 8 <= 2 ^ 64 /\ 0 <= flagp
                 /\ flagp + 1 <= 2 ^ 64) by (clear - F0 FHI AFT AHi EKS RF FLagb; lia).
    pose proof (A_infwX1.lv_memEF_agree M' F (shadow_of F) flagp ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)
                  ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)) as AG3.
    pose proof (A_infwX1.lv_memEF_grows M' F (shadow_of F) flagp) as GR3.
    pose proof (A_infwX1.lv_memEF_flag M' F (shadow_of F) flagp FLagb) as FL0.
    change (InflA_Lv7a.lv_memEF M' F (shadow_of F) flagp) with m2 in AG3, GR3, FL0.
    assert (GRA : forall x, m x <> None -> m2 x <> None) by (intros x H; apply GR3, GR2, GR, H).
    assert (WMA : wmono psegs m m2) by exact (ShadowKitA.wmono_grow psegs m m2 GRA).
    (* the loop's end *)
    assert (P0E : ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) c)) = 0) by reflexivity.
    rewrite P0E in FRM.
    pose proof LRq as LRq'. unfold InflateInv.LRNGq in LRq'. cbv zeta in LRq'.
    destruct LRq' as (_ & _ & _ & EWN & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rp & Rl & Rpl & _).
    set (put1 := ir_put (w_r w')) in *.
    assert (PU : 0 <= put1 <= out_cap) by (clear - Rp Rl Rpl; lia).
    assert (WN0 : 0 <= arr_len (is_window sT)) by (clear - CWB; lia).
    (* the record: the final footprint inside the entry's, inside the entry's DSL ranges RGE *)
    set (RGE := ZtRepA.head_rangesA HA (is_head ist, hd)).
    assert (KEPT : ZiHdKept.hbufs_kept hd (snd x'))
      by exact (ZiHdKept.hrel_short hd (snd x') HREL (InflHdFrA.hshort_of_hrepA6 M' hp hb (snd x') HRP)).
    assert (SUBF : forall x, InflHdSA.hfpA6 hp hb (snd x') x -> InflHdSA.hfpA6 hp hb hd x)
      by exact (InflHdFrA.hfpA6_hrel M' hp hb hd (snd x') HREL HRP).
    assert (SUBR : forall x, InflHdSA.hfpA6 hp hb (snd x') x -> MemRel.in_franges RGE x)
      by (intros x Hx; exact (A_infwHJRp.hfpA6_in_ranges HA (is_head ist) hp hb hd x HAT HBOF (SUBF x Hx))).
    assert (RGAM : forall r, In r RGE -> amem_rng (fst r) (snd r))
      by (intros r Hr; exact (proj1 (proj2 (HRNG HI0 r Hr)))).
    assert (IMGR : forall a, a < AddrAU.img_hi -> ~ MemRel.in_franges RGE a).
    { intros a Ha Hin. destruct (InflHdFrA.in_franges_In RGE a Hin) as (b & k & Hi & Hr).
      destruct (HRNG HI0 (b, k) Hi) as (_ & _ & IH & _). cbn [fst snd] in IH. clear - Ha Hr IH. lia. }
    assert (RGSH : forall P n, amem_rng P n -> 0 < n -> MemRel.disj_franges RGE (shadow_of P) (Z.of_nat (nshz P n))).
    { intros P n AP0 N0 y Hy Hin. destruct (InflHdFrA.in_franges_In RGE y Hin) as (b & k & Hi & Hr).
      exact (InflHdFrA.client_not_shadow P n b k y AP0 (RGAM (b, k) Hi) N0 Hr Hy). }
    (* the patched memory MP: the body's exit memory off the final record, the entry's on it *)
    set (MP := A_infwHJRp.patchA hp hb (snd x') m' M').
    set (m2p := InflA_Lv7a.lv_memEF MP F (shadow_of F) flagp).
    pose proof (A_infwX1.lv_memEF_agree MP F (shadow_of F) flagp ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)
                  ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)) as AG3P.
    pose proof (A_infwX1.lv_memEF_grows MP F (shadow_of F) flagp) as GR3P.
    pose proof (A_infwX1.lv_memEF_flag MP F (shadow_of F) flagp FLagb) as FL0P.
    change (InflA_Lv7a.lv_memEF MP F (shadow_of F) flagp) with m2p in AG3P, GR3P, FL0P.
    destruct (A_infwHX2.patchA_grow hp hb (snd x') m' M' GR2) as (GR2P & GRPM).
    fold MP in GR2P, GRPM.
    assert (GRAP : forall x, m x <> None -> m2p x <> None) by (intros x H; apply GR3P, GR2P, GR, H).
    assert (WMAP : wmono psegs m m2p) by exact (ShadowKitA.wmono_grow psegs m m2p GRAP).
    assert (FRMP : forall x : word, ~ InflA_CallF.bodyXA v 0 put1 (bv_unsigned x) ->
                   ~ (W <= bv_unsigned x < W + arr_len (is_window sT)) -> MP x = m' x).
    { intros x Hx HW. unfold MP. destruct (A_infwHX2.hfpA6_dec hp hb (snd x') (bv_unsigned x)) as [B|B].
      - exact (A_infwHX2.patchA_on hp hb (snd x') m' M' x B).
      - rewrite (A_infwHX2.patchA_off hp hb (snd x') m' M' x B). apply FRM; [| exact HW].
        intros [B'|B']; [exact (Hx B') | exact (B B')]. }
    (* the two return memories agree off the final record, so off RGE *)
    assert (OFFF : forall x : word, ~ InflHdSA.hfpA6 hp hb (snd x') (bv_unsigned x) -> m2 x = m2p x).
    { intros x Hx. unfold m2, m2p. apply A_infwHX2.lv_memEF_pt. unfold MP.
      symmetry. exact (A_infwHX2.patchA_off hp hb (snd x') m' M' x Hx). }
    assert (OFFR : MemRel.agree_out RGE m2p m2) by (intros x Hx; apply OFFF; intros B; exact (Hx (SUBR _ B))).
    assert (AGP : MemRel.agree_out RGE M' MP).
    { intros x Hx. unfold MP. apply A_infwHX2.patchA_off. intros B. exact (Hx (SUBR _ B)). }
    (* the whole call's writes, at the patched memory *)
    pose proof (A_infwX1.x_chain L m m' MP m2p (InflCtx6a.ca_R0 v) (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap
                  (arr_len (is_window sT)) flush (zs_total_out z) F flagp 0 put1 AG FRMP AG3P XL (Z.le_refl 0)) as KA.
    (* the stream's objects in blocks *)
    destruct BK as (BKS & BKW).
    assert (H0hdr : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbv; discriminate).
    assert (BS := A_infwX6.inblk_of_grant _ LB LBL FK F _ _ S _ BKS H0hdr).
    assert (BP := A_infwX6.inblk_of_blocks LB LBL FK F pv 112 PVB).
    assert (BO : 0 < out_cap -> A_infwX5.inblkA (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) outp out_cap)
      by (intros H; exact (A_infwX6.inblk_of_blocks LB LBL FK F outp out_cap (proj1 (proj2 (OPOS H))))).
    assert (WNZ : 0 < arr_len (is_window sT) -> W <> 0) by (clear - CWB; lia).
    assert (BW : 0 < arr_len (is_window sT) ->
                 A_infwX5.inblkA (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) W (arr_len (is_window sT))).
    { intros H. pose proof (WNZ H) as HW.
      destruct (is_window_blk sT) as [bw|] eqn:EB; [| exfalso; apply HW; apply (proj2 WIFF); reflexivity].
      exact (A_infwX6.inblk_of_grant _ LB LBL FK F _ _ W _ BKW H0hdr). }
    assert (TB : forall b : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z), In b (LB ++ LBL) ->
                 In (to_ablock b) (map to_ablock (LB ++ LBL) ++ FK))
      by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
    (* 1. the heap at the return: case R's at the patched memory, then FSH over RGE *)
    assert (HEAP2p : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m2p)
      by exact (A_infwX5.x_heap AI FSH FREL L RNG (psa_m s) _ m' MP m2p (InflCtx6a.ca_R0 v) (bv_unsigned sp) lo pv S inp
                  outp W (zlength inb) out_cap (arr_len (is_window sT)) flush (zs_total_out z) F flagp put1 HEAP' FRMP GR2P
                  (fun a Ha => A_infwHX2.patchA_keep hp hb (snd x') m' M' _ (HDS a Ha))
                  (fun c0 pos Hc Hp => A_infwHX2.patchA_keep hp hb (snd x') m' M' _ (FLS c0 pos Hc Hp))
                  XL ATL LOSP PU WN0 BS BP BO BW AG3P GR3P eq_refl FL0P).
    assert (HEAP2 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m2).
    { apply (FSH L RNG (psa_m s) _ m2p m2 (map (fun r => (fst r, fst r + snd r)) RGE) HEAP2p).
      - intros x Hx. exact (OFFR x (A_infwHX2.outside_map_nin RGE _ Hx)).
      - exact (ShadowKitA.wmono_grow _ m2p m2 (A_infwHX2.lv_memEF_grow MP M' F (shadow_of F) flagp GRPM)).
      - apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv. destruct Hiv as (r & <- & Hr). cbn [fst snd].
        destruct (HRNG HI0 r Hr) as ((b & Hb & B1 & B2) & _). left. right. left. exists (to_ablock b).
        split; [exact (TB b Hb)|]. unfold to_ablock, ab3_addr, ab3_size in *. cbn. clear - B1 B2. lia.
      - intros a Ha. unfold m2, m2p. apply A_infwHX2.lv_memEF_pt. unfold MP. symmetry.
        exact (A_infwHX2.patchA_keepM hp hb (snd x') m' M' _ (HDS a Ha)).
      - intros c0 pos Hc Hp. unfold m2, m2p. apply A_infwHX2.lv_memEF_pt. unfold MP. symmetry.
        exact (A_infwHX2.patchA_keepM hp hb (snd x') m' M' _ (FLS c0 pos Hc Hp)). }
    split; [exact HEAP2|].
    (* 2. the D-state's cells, off the call's writes and off the record *)
    pose proof (InflMem6a.fa_ofA_bounds (bv_unsigned sp)) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
    pose proof (IbPostA.sh_rng (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384)) as RA.
    pose proof (IbPostA.sh_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)) as RK.
    assert (WIMG : 0 < arr_len (is_window sT) -> AddrAU.img_hi <= W).
    { intros H. destruct (WFACT (WNZ H)) as (_ & _ & _ & HW & _). exact HW. }
    split.
    { apply (A_uwhookA.aef_cells_eqonU m m2 d AEF). intros a Ha. unfold A_uwhookA.eqonU.
      split; [| exact (WMA (Mem.wa a))].
      transitivity (m2p (Mem.wa a)).
      - apply OFFR. rewrite Mem.wa_unsigned by (clear - Ha; lia). exact (IMGR a (proj2 Ha)).
      - apply KA. rewrite Mem.wa_unsigned by (clear - Ha; lia).
        exact (A_infwX1.x_img_off L (bv_unsigned sp) S pv outp put1 W (arr_len (is_window sT)) lo a Ha HML LOSP ALF SIMG
                 PIMG OIMG WIMG). }
    (* 3. the read-only image, the runtime's cells, the stack *)
    destruct HLM as (n0 & rt & LM). destruct LM as [Lrod Lsc Llens Lwork Lcodes Lwin Lin Lout Lzs Lfr Lputc Lnextc Loutc Lretc Lleftc
                                              Lsh Lrt Linv Lawin LmapF LmapN LmapZ LmapS LmapP LmapW Lmapcs].
    pose proof FKF as (FKS & _ & FKL). unfold v in LmapN, FKS, FKL.
    cbn [A_infwHJRe.infw_cvAh InflCtx6a.ca_NF] in LmapN, FKS, FKL. unfold InflCtx6a.IA_NFR in LmapN.
    destruct (A_infwX1.x_misc m M' m2 lo (bv_unsigned sp) F flagp AG3
                ltac:(intros x Hx; apply LmapN; clear - Hx; lia) FKS FKL
                ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ALF; clear - ALF FLO; lia)
                ltac:(clear - FLagb; lia) Linv Lrt STK ltac:(unfold HIGHMEM_LO in HML; clear - HML; lia) GRA)
      as (MI2 & RT2 & STK2).
    split; [exact MI2|]. split; [exact RT2|]. split; [exact STK2|].
    (* 4. the stack window's shadow: case R's at the patched memory, both ends moved across RGE (client, not shadow) *)
    pose proof Lsh as (Ss & Sz & Si & Sp & Sw & Slf & Sdf & Sor & Shb & Sstk). unfold v in Sstk, Ss, Sz, Sw.
    cbn [A_infwHJRe.infw_cvAh InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP InflCtx6a.ca_WB InflCtx6a.ca_WN
         InflCtx6a.ca_NO InflCtx6a.ca_P0] in Sstk, Ss, Sz, Sw.
    unfold StackA.stk_shz0, InflCtx6a.IA_CSTK in Sstk.
    assert (OAMp : 0 < put1 -> amem_rng outp put1) by (intros _; clear - OAM PU; unfold amem_rng in *; lia).
    assert (WAM : 0 < arr_len (is_window sT) -> amem_rng W (arr_len (is_window sT))).
    { intros H. destruct (WFACT (WNZ H)) as (_ & _ & _ & _ & _ & HA'). exact HA'. }
    assert (AMK : amem_rng (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384)
      by (unfold amem_rng; right; clear - Fa1 HML LOSP SPL; lia).
    assert (AMS : amem_rng (bv_unsigned sp - 17152) 17152) by (unfold amem_rng; right; clear - HML LOSP SPL; lia).
    assert (SstkP : shz0 psegs MP (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384)
      by exact (ShadowE1.shz0_agree psegs RGE M' MP _ 16384 AGP (RGSH _ 16384 AMK ltac:(lia)) Sstk).
    assert (STZ2p : stk_shz0 psegs m2p (bv_unsigned sp) 17152)
      by exact (A_infwX1.x_stz L m MP m2p (bv_unsigned sp) lo F flagp S pv outp put1 W (arr_len (is_window sT)) KA AG3P
                  STZ SstkP XL FG ATL HML LOSP SAM PAM OAMp WAM).
    assert (STZ2 : stk_shz0 psegs m2 (bv_unsigned sp) 17152).
    { unfold StackA.stk_shz0 in STZ2p |- *.
      exact (ShadowE1.shz0_agree psegs RGE m2p m2 _ 17152 OFFR (RGSH _ 17152 AMS ltac:(lia)) STZ2p). }
    split; [unfold INFW_STACK_A; exact STZ2|].
    (* 5. the frame rule: case R's at the patched memory, then off the final record (its DSL footprint is spared) *)
    pose proof (A_infwX6.x_hbl AI FFA L RNG (psa_m s) _ m' F HEAP' FKA) as HBL.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F) with flagp in HBL.
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
    destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
    assert (OBJ : forall a, (S <= a < S + 7176) \/ (pv <= a < pv + 112) \/ (outp <= a < outp + out_cap)
                            \/ (W <= a < W + arr_len (is_window sT)) ->
                  infXA (LibRepA.bmapA (d_blocks d) LBL) HA pv ist outp out_cap hp (snd x') a).
    { intros a [Ha | [Ha | [Ha | Ha]]]; unfold infXA.
      - right; left. destruct BKS as (blk & Eb & ES & EN). exists (is_self_blk ist), blk.
        split; [unfold LibRepA.inf_blksA; left; reflexivity|]. rewrite <- ESB0. split; [exact Eb|].
        unfold ab3_addr, ab3_size. unfold ZRepA.hka_hdr, ZRepA.HKA_FA, A_hookStmt.HOOK_HDR_A in ES.
        unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in EN. clear - Ha ES EN. lia.
      - left. unfold LibRepA.fp_strmA. exact Ha.
      - right; right; left. exact Ha.
      - right; left. assert (HW : 0 < arr_len (is_window sT)) by (clear - Ha; lia). pose proof (WNZ HW) as HW'.
        destruct (is_window_blk sT) as [bw|] eqn:EB; [| exfalso; apply HW'; apply (proj2 WIFF); reflexivity].
        cbn in BKW. destruct BKW as (blk & Eb & ES & EN). exists bw, blk.
        split; [unfold LibRepA.inf_blksA, LibRepA.oblkA; rewrite <- EWB0; try rewrite EB; right; left; reflexivity|].
        split; [exact Eb|]. unfold ab3_addr, ab3_size. unfold ZRepA.hka_hdr, ZRepA.HKA_FA, A_hookStmt.HOOK_HDR_A in ES.
        clear - Ha ES EN. lia. }
    assert (HCIr : forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI)
      by (intros iv Hiv; split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv)
                                | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv)]).
    (* the body keeps the live blocks off its objects, at the patched memory: the entry record's bytes off the final
       one by the body's frame (the record is off the body's own writes, hctxA), the rest by KP1 *)
    assert (KP1P : FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, out_cap); (W, arr_len (is_window sT)); (F, 64);
                                       (shadow_of F, 8)] (map to_ablock (LB ++ LBL) ++ FK) m' MP).
    { intros a Ha HnO HB. unfold MP.
      destruct (A_infwHX2.hfpA6_dec hp hb (snd x') a) as [B|B].
      - apply A_infwHX2.patchA_on. rewrite (Mem.wa_unsigned a Ha). exact B.
      - rewrite A_infwHX2.patchA_off by (rewrite (Mem.wa_unsigned a Ha); exact B).
        destruct (A_infwHX2.in_franges_dec RGE a) as [IR|IR].
        + pose proof (A_infwHX2.hd_off_bodyXA v RNG hb hd m' 0 put1 a C HCX HR6
                        (A_infwHX2.rg_hfpA6 HA (is_head ist) hp hb hd a HAT HBOF IR) (Z.le_refl 0) (proj2 PU))
            as (NB & NW).
          apply FRM; rewrite (Mem.wa_unsigned a Ha); [| exact NW].
          intros [B'|B']; [exact (NB B') | exact (B B')].
        + apply KP1; [exact Ha | | exact HB]. rewrite A_infwHJRp.in_franges_app.
          intros [X|X]; [exact (HnO X) | exact (IR X)]. }
    split.
    { intros a Ha Hcl Hx.
      destruct (A_infwX4.x_frame CI _ L m m' MP m2p _ (bv_unsigned sp) lo F flagp S pv outp out_cap put1 W
                  (arr_len (is_window sT)) KA KP0 KP1P AG3P WMAP STZ STZ2p XL FG ATL HML LOSP FBLK FLB HBL HCIr SAM PAM
                  (fun H => proj1 (OPOS H)) WAM PU OBJ a Ha Hcl Hx) as (E1 & _).
      split; [| exact (WMA (Mem.wa a))].
      transitivity (m2p (Mem.wa a)); [| exact E1].
      apply OFFF. rewrite (Mem.wa_unsigned a Ha). intros B. apply Hx.
      unfold infXA. right; right; right; left. split; [exact HPN|].
      exact (A_infwHX2.hfpA6_dslA HA (is_head ist) hp hb hd (snd x') a HAT HBOF KEPT B). }
    (* 6-9. the stream at the return. The model: the head-erased twin's carrier, its result's facts and blocks, and
       the machine's exit state against it (brel: equal up to is_length) *)
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. clear - INBB INL OCAP ZR1 ZR2 ZR3 ZR4.
      repeat split; try exact INBB; lia. }
    assert (N4 : ZIface.zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; clear - INL; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiInflCarU.CAR_SEQ ist sT CARi SQ RG) as CART.
    assert (CART0 : InflateCarDef.CAR (iset_head sT 0)) by exact CART.
    pose proof (InflateResFacts.infl_res_facts_car ans (iset_head sT 0) (mkZCall inb out_cap z) flush CART0 eq_refl ZC N4)
      as RFX.
    pose proof (InflateCarInflate.car_p ivar_16 eq_refl ans (iset_head sT 0) (mkZCall inb out_cap z) flush CART0 ZC N4)
      as CARJ.
    pose proof (ZiInflHmU.inflate_p_ibw ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush ASK) as IBJ.
    unfold ZiInflHmU.ibw in IBJ. injection IBJ as ESBJ EWBJ EWLJ.
    change (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush) with pJ
      in RFX, CARJ, ESBJ, EWBJ, EWLJ.
    pose proof BRL as (B1 & B2 & B3 & B4).
    assert (FR2 : snd (fst pJ) = zret_of_icall (InflCallC.cunpad (w_c wf)) rcf) by exact (eq_sym B4).
    pose proof (InflateCarInflate.car_brel (w_s wf) (fst (fst pJ)) CARJ B1 B2 B3) as CARW.
    assert (ESBW : is_self_blk (w_s wf) = is_self_blk sT)
      by (transitivity (is_self_blk (fst (fst pJ))); [exact (f_equal is_self_blk B1) | exact ESBJ]).
    assert (EWBW : is_window_blk (w_s wf) = is_window_blk sT)
      by (transitivity (is_window_blk (fst (fst pJ))); [exact (f_equal is_window_blk B1) | exact EWBJ]).
    assert (EWLW : arr_len (is_window (w_s wf)) = arr_len (is_window sT))
      by (transitivity (arr_len (is_window (fst (fst pJ))));
          [exact (f_equal (fun s0 => arr_len (is_window s0)) B1) | exact EWLJ]).
    rewrite FR2 in RFX, MV. rewrite FR2.
    unfold InflateResFacts.res_facts in RFX.
    destruct (A_infwX2.fin_callA v stop w' wf rcf EF LRq HNX)
      as (Ni & Ai & NAi & No & Ao & NAo & NPut & ERW & EOB & EIN & EMS).
    unfold v in NAi, NAo. cbn [A_infwHJRe.infw_cvAh InflCtx6a.ca_NI InflCtx6a.ca_NO] in NAi, NAo.
    set (c' := w_c wf) in *. set (s' := w_s wf) in *.
    cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in
         ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in RFX, MV |- *.
    destruct RFX as (Rti & Rto & Rad & Rdt & Rrc & Rcons & Rolen & Rbytes).
    (* the objects apart from the hbuf frame and its slot flag (HBL over their blocks) *)
    assert (APB : forall P n, (exists b, In b (map to_ablock (LB ++ LBL) ++ FK) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= P
                                         /\ P + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                                     + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
                  (P + n <= F \/ F + 64 <= P) /\ (P + n <= flagp \/ flagp + 1 <= P)).
    { intros P n (b & Hb & B1' & B2'). destruct (HBL b Hb) as (_ & _ & _ & H1 & H2). clear - B1' B2' H1 H2. lia. }
    assert (APP : (pv + 112 <= F \/ F + 64 <= pv) /\ (pv + 112 <= flagp \/ flagp + 1 <= pv)).
    { apply APB. destruct PVB as (b & Hb & B1' & B2'). exists (to_ablock b). split; [exact (TB b Hb)|].
      unfold to_ablock, ab3_addr, ab3_size in *. cbn. clear - B1' B2'. lia. }
    assert (APS : (S + 7176 <= F \/ F + 64 <= S) /\ (S + 7176 <= flagp \/ flagp + 1 <= S)).
    { apply APB. destruct BKS as (blk & Eb & ES & EN). exists (to_ablock blk).
      split; [apply TB; apply in_or_app; right; exact (A_infwX6.bmapA_InX _ _ _ _ Eb)|].
      unfold to_ablock. cbn. unfold ZRepA.hka_hdr, ZRepA.HKA_FA, A_hookStmt.HOOK_HDR_A in ES.
      unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in EN. clear - ES EN. lia. }
    assert (APW : 0 < arr_len (is_window sT) ->
                  (W + arr_len (is_window sT) <= F \/ F + 64 <= W)
                  /\ (W + arr_len (is_window sT) <= flagp \/ flagp + 1 <= W)).
    { intros HW. pose proof (WNZ HW) as HW'. apply APB.
      destruct (is_window_blk sT) as [bw|] eqn:EB; [| exfalso; apply HW'; apply (proj2 WIFF); reflexivity].
      cbn in BKW. destruct BKW as (blk & Eb & ES & EN). exists (to_ablock blk).
      split; [apply TB; apply in_or_app; right; exact (A_infwX6.bmapA_InX _ _ _ _ Eb)|].
      unfold to_ablock. cbn. unfold ZRepA.hka_hdr, ZRepA.HKA_FA, A_hookStmt.HOOK_HDR_A in ES. clear - ES EN. lia. }
    assert (APO : 0 < out_cap -> (outp + out_cap <= F \/ F + 64 <= outp) /\ (outp + out_cap <= flagp \/ flagp + 1 <= outp)).
    { intros HO. apply APB. destruct (OPOS HO) as (_ & (b & Hb & B1' & B2') & _). exists (to_ablock b).
      split; [exact (TB b Hb)|]. unfold to_ablock, ab3_addr, ab3_size in *. cbn. clear - B1' B2'. lia. }
    assert (F47 : 0 <= F /\ F + 64 <= 2 ^ 47) by (clear - F0 FHI AFT AHi EKS; lia).
    (* the epilogue's stores miss the objects and their shadow *)
    assert (DZ := A_infwX3.obj_disj pv 112 F flagp PAM (proj1 APP) (proj2 APP) (proj1 F47) (proj2 F47)).
    assert (DS := A_infwX3.obj_disj S 7176 F flagp SAM (proj1 APS) (proj2 APS) (proj1 F47) (proj2 F47)).
    assert (DW : arr_len (is_window sT) <> 0 -> MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] W (arr_len (is_window sT))).
    { intros HW. assert (HW' : 0 < arr_len (is_window sT)) by (clear - HW WN0; lia).
      exact (A_infwX3.obj_disj W _ F flagp (WAM HW') (proj1 (APW HW')) (proj2 (APW HW')) (proj1 F47) (proj2 F47)). }
    (* the record at the return: hrepA6 across the epilogue's stores (the record lies in blocks of the list, apart
       from the hbuf frame and its slot flag), then the DSL record *)
    assert (RGAP : forall a n, In (a, n) RGE -> (a + n <= F \/ F + 64 <= a) /\ (a + n <= flagp \/ flagp + 1 <= a)).
    { intros a n Hi. destruct (HRNG HI0 (a, n) Hi) as ((b & Hb & B1' & B2') & _). cbn [fst snd] in B1', B2'.
      apply APB. exists (to_ablock b). split; [exact (TB b Hb)|].
      unfold to_ablock, ab3_addr, ab3_size in *. cbn. clear - B1' B2'. lia. }
    assert (HR62 : InflHdSA.hrepA6 m2 hp hb (snd x')).
    { pose proof HR6 as (Hh0 & Hhal & Hh80 & Himg & Ham & _).
      destruct (RGAP hp 80 (A_infwHX2.rg_head_in HA (is_head ist) hp hd HAT)) as (HF1 & HF2).
      apply (InflHdFrA.hrepA6_agree _ M' m2 hp hb (snd x') HRP AG3 GR3).
      - intros y Hin Hfp. destruct (InflHdFrA.in_franges_In RGE y (SUBR y Hfp)) as (a & n & Hi & Hr).
        destruct (RGAP a n Hi) as (A1 & A2).
        exact (A_infwX3.obj_disj a n F flagp (RGAM (a, n) Hi) A1 A2 (proj1 F47) (proj2 F47) y Hr Hin).
      - apply (A_infwX3.sh_disj hp 80 F flagp Hhal eq_refl eq_refl
                 ltac:(clear - Ham Hh0; unfold amem_rng, SHB, HIGHMEM_LO in Ham; lia)
                 ltac:(clear - Ham; unfold amem_rng, SHB, HIGHMEM_LO in Ham; lia) F64 HF1 FBLK FLB).
      - (* r1 (InflHdSA r2): each present buffer's shadow is off the epilogue's stores; the buffer lies in RGE *)
        apply (InflHdFrA.obufs_shA_of _ M' hp hb (snd x') HRP). intros p o _ Hin.
        apply A_infwHX2.obuf_shA0_epiA; [clear - F0; lia | exact F64 | | clear - FB; lia | |].
        { unfold ABase.sclr. destruct FBLK as [(_ & X)|(X & _)]; [left; exact X | right; exact X]. }
        { unfold ABase.sclr. destruct FLB as [(_ & X)|(X & _)]; [left; exact X | right; exact X]. }
        intros l El Hl. subst o.
        apply (A_infwHX2.buf_in_rgA RGE p (zlength l) F RGAM (fun a n Hi => proj1 (RGAP a n Hi)) Hl).
        intros x Hx. apply SUBR, Hin. cbn [InflHdSA.obuf_inA]. exact Hx. }
    assert (HRA : hrepA m2 HA (is_head ist) (snd x'))
      by exact (A_infwHX1.hrepA_of6A m m2 HA (is_head ist) hp hd (snd x') hb (HREP HPN) HAT WMA HBOF HR62 HREL).
    (* LMEMA at the loop's end, on the call constants (the struct's head cell holds hp) *)
    unfold v in Lzs, Lsc, Llens, Lwork, Lcodes, Lwin, Lout, LmapZ.
    cbn [A_infwHJRe.infw_cvAh InflCtx6a.ca_ZP InflCtx6a.ca_S InflCtx6a.ca_I0 InflCtx6a.ca_P0 InflCtx6a.ca_WB
         InflCtx6a.ca_WN InflCtx6a.ca_fa InflCtx6a.ca_ff InflCtx6a.ca_opq InflCtx6a.ca_hd wset_r w_s w_c w_r irset_next
         ir_put]
      in Lzs, Lsc, Llens, Lwork, Lcodes, Lwin, Lout, LmapZ.
    fold c' s' in Lzs, Lsc, Llens, Lwork, Lcodes, Lwin, Lout.
    unfold InflCtx6a.izsA in Lzs.
    destruct Lzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
    destruct WR as (WRS & WRW & WRP).
    pose proof (wr_at_transport psegs m m2 pv _ WRP WMA) as WRZ.
    destruct (A_infwX2.x_zs M' m2 F flagp pv S (inp - 4) outp (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) c'
                {| zs_total_in := ic_total_in c'; zs_total_out := ic_total_out c'; zs_adler := ic_adler c';
                   zs_data_type := ic_data_type c'; zs_msg := ic_msg c' |}
                AG3 DZ WRZ PV0 PV8 PV64 PIMG Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88
                eq_refl eq_refl eq_refl eq_refl eq_refl MV Rti Rto Rad Rdt) as (ZS2 & CUR2).
    (* the state's cells and shadow *)
    assert (WNe : W <> 0 -> arr_len (is_window sT) <> 0).
    { intros HW. destruct (WFACT HW) as (HB & HL & _). rewrite HL. apply Z.pow_nonzero; [lia | apply HB]. }
    destruct (A_infwX3.x_state M' m2 F flagp pv S W (arr_len (is_window sT)) (iset_head s' hp) AG3 DS DW
                ltac:(clear - SIMG; lia) ltac:(clear - S47; lia) ltac:(clear - CWB; lia) ltac:(clear - CWB; lia)
                Lsc Llens Lwork Lcodes Lwin) as (SC2 & CL2 & CW2 & CC2 & WC2).
    pose proof (InflCtx6a.ia_W8 _ C) as CW8. unfold v in CW8.
    cbn [A_infwHJRe.infw_cvAh InflCtx6a.ca_WB InflCtx6a.ca_WN] in CW8.
    assert (SHW' : 0 < arr_len (is_window sT) ->
                   MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] (shadow_of W)
                     (Z.of_nat (nshz W (arr_len (is_window sT))))).
    { intros HW. destruct (WFACT (WNZ HW)) as (_ & _ & Wm & _ & W47 & _).
      assert (WN8 : arr_len (is_window sT) mod 8 = 0).
      { destruct (IbPostA.mod_ex W 16 ltac:(lia) Wm) as (q & Eq). rewrite Eq in CW8.
        replace (16 * q + arr_len (is_window sT)) with (arr_len (is_window sT) + 2 * q * 8) in CW8 by ring.
        rewrite Z.mod_add in CW8 by lia. exact CW8. }
      apply (A_infwX3.sh_disj W _ F flagp); [| exact WN8 | exact HW | clear - CWB; lia | exact W47 | exact F64
                                              | exact (proj1 (APW HW)) | exact FBLK | exact FLB].
      destruct (IbPostA.mod_ex W 16 ltac:(lia) Wm) as (q & Eq). rewrite Eq. replace (16 * q) with ((2 * q) * 8) by ring.
      apply Z.mod_mul. lia. }
    assert (SHP := A_infwX3.sh_disj pv 112 F flagp PV8 eq_refl ltac:(lia) ltac:(clear - PV0; lia)
                     ltac:(clear - PAM; unfold amem_rng, SHB, HIGHMEM_LO in PAM; lia) F64 (proj1 APP) FBLK FLB).
    assert (S8 : S mod 8 = 0).
    { destruct (IbPostA.mod_ex S 16 ltac:(lia) S16) as (q & Eq). rewrite Eq. replace (16 * q) with ((2 * q) * 8) by ring.
      apply Z.mod_mul. lia. }
    assert (SHS := A_infwX3.sh_disj S 7176 F flagp S8 eq_refl ltac:(lia) ltac:(clear - SIMG; lia) S47 F64 (proj1 APS)
                     FBLK FLB).
    destruct (A_infwX3.x_shz M' m2 F flagp pv S W (arr_len (is_window sT)) AG3 SHP SHS SHW' ltac:(clear - CWB; lia) WN0
                Sz Ss Sw) as (ZS3 & SS3 & SW3).
    (* 6. srep at the return: the machine's exit state with sT's head id, its head cell at hp *)
    split.
    { apply (A_infwHX2.srep_at_hz_of _ _ _ m2 _ HA pv _ s' (is_head sT) S W hp).
      - exact ZS2.
      - exact GA.
      - exact SC2.
      - exact CL2.
      - exact CW2.
      - exact CC2.
      - intros HW. rewrite EWLW. exact (WC2 (WNe HW)).
      - exact (A_infwX6.isk_rangesA_of_car s' CARW).
      - unfold ZiRepA.isk_blocksA. rewrite ESBW, EWBW, EWLW. exact (conj BKS BKW).
      - unfold ZiRepA.isk_wrA. rewrite EWLW. split; [exact (wr_at_transport psegs m m2 S _ WRS WMA)|].
        split; [intros HW; exact (wr_at_transport psegs m m2 W _ (WRW HW) WMA) | exact WRZ].
      - unfold ZiRepA.isk_apartA. rewrite EWLW. exact AP.
      - exact (A_infwX6.isk_invA_of_car s' sT S W pv CARW IV EWBW EWLW).
      - unfold ZiRepA.isk_shA. split; [exact ZS3|]. split; [exact SS3|].
        intros HW. rewrite EWLW. apply SW3. pose proof (WNe HW) as HN. clear - HN WN0. lia. }
    (* 7. the cursors *)
    split.
    { replace (inp + (ic_next_in c' - 4)) with (inp - 4 + ic_next_in c') by ring.
      replace (zlength inb - (ic_next_in c' - 4)) with (ic_avail_in c') by (clear - NAi; lia).
      rewrite IbPostKitA.zlength_slice0A by exact No.
      replace (out_cap - ic_next_out c') with (ic_avail_out c') by (clear - NAo; lia).
      exact CUR2. }
    (* 8. the output *)
    assert (NP1 : ic_next_out c' = put1) by (rewrite NPut, ERW; reflexivity).
    rewrite NP1.
    pose proof OUTC as (_ & WO). cbn [cells_size csize] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by (clear - OCAP; lia).
    pose proof (wr_at_transport psegs m m2 outp _ WO WMA) as WRO.
    assert (DO : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] outp put1).
    { destruct (Z_lt_le_dec 0 put1) as [HP|HP].
      - assert (HO : 0 < out_cap) by (clear - HP PU; lia). destruct (APO HO) as (A1 & A2).
        apply (A_infwX3.obj_disj outp put1 F flagp (OAMp HP)); [clear - A1 PU; lia | clear - A2 PU; lia | apply F47 | apply F47].
      - intros x Hx. clear - Hx HP. lia. }
    rewrite ERW in Lout.
    split; [exact (A_infwX3.x_out M' m2 F flagp outp out_cap put1 (ic_outbuf c') WRO OIMG
                     ltac:(clear - OAM; unfold amem_rng, SHB, HIGHMEM_LO in OAM; lia) PU Lout AG3 DO)|].
    (* 9. the model's ranges, and the record at hp *)
    rewrite <- NP1.
    split; [exact Rcons|]. split; [exact (proj2 Rolen)|]. split; [exact Rrc|]. split; [exact Rbytes | exact HRA].
  Qed.
End XH.
