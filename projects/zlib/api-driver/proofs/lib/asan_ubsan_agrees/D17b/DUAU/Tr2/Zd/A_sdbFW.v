From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout ZSLayout FillWinMem SymEx2Expr SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWin6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aK. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemset6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aProofF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdtStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdbStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdbF.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.
Module SK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.
Module SKA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.
Module CBr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.
Module SDC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aC.
Module SDD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aD.

Lemma evtF_of_mstepsF_mkR : forall segs RNG (Q : machine_state -> Prop) (R F : bvmap 5 word) (pc pc' : word) (fc : bv 32)
    (m m' ro : word -> option byte) (R' : bvmap 5 word),
  RF.rfull R ->
  mstepsF segs RNG (@OP.mkst (OP.mkFP F fc) R pc m ro) (@OP.mkst (OP.mkFP F fc) R' pc' m' ro) ->
  (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
     R' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
     evtF segs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F pc' fc None m' ro)) ->
  evtF segs RNG Q (MS R F pc fc None m ro).
Proof.
  intros segs RNG Q R F pc pc' fc m m' ro R' HR HS HQ.
  rewrite !BK.mkst_MS in HS.
  pose proof (RF.msteps_rfull segs _ _ (mstepsF_msteps segs RNG _ _ HS) HR) as HR'. cbn [ms_regs MS] in HR'.
  destruct HR' as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20
                   & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & E).
  destruct (HQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E) as (ms2 & H2 & HQ2).
  exists ms2. split; [| exact HQ2]. eapply mstepsF_trans; [exact HS|]. rewrite E. exact H2.
Qed.

Lemma rw_split1 : forall (m : mem) A c cs,
  rw_cells psegs m A (c :: cs) -> rw_cells psegs m A [c] /\ rw_cells psegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. apply (proj1 (SK.rw_cells_app psegs m A [c] cs)) in H. cbn [cells_size] in H.
  rewrite Nat.add_0_r in H. exact H.
Qed.

Lemma shadow_of_div : forall x, 0 <= x -> shadow_of x = x / 2 ^ 3 + 2147450880.
Proof. intros x Hx. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6aW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkBridgeA.

Lemma cell_at_eq : forall (m : mem) A B n v, A = B ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m A n v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m B n v.
Proof. intros m A B n v E H. subst B. exact H. Qed.

Local Ltac keep_cell F HAG LFFk m m' :=
  eapply rw_at_eq; [| eapply (SKA.rw_cells_agree psegs _ m m'); [exact F | exact HAG |]];
  [ cbn [cells_size csize Nat.add]; lia |];
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; apply LFFk; cbn [cells_size csize Nat.add] in Hx; lia.

Section Proof.
Context {rc : runConstT}.

Theorem asdA_body_ok : asdA_body.
Proof using .
  intros RNG F fc sp lo pv S Q m p zp ds ROM nxt avl wv jA j40 j64 jB x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
         y3 y4 y5 y6 y7 y9 a1 a2 a3 y14 y15 y16 y17 y20 y21 y24 y28 y29 y30 y31 GEO FP ST MI RTC FR EPV ENV WV K.
  destruct ENV as (HFW & HF & Hwrap0 & HD2 & PV2 & HROM & ROM_local & HUB & HSHW & HAM & HINP & HLFimg & HAP & L0 & HB0
                   & Hq0 & Hhw0 & HUBT).
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
  pose proof FP as (P1 & P2 & P3 & P4 & P5 & P6).
  unfold HIGHMEM_LO in G4. unfold amem_rng, SHB, HIGHMEM_LO in G7, G11.
  assert (HFRimg : forall x, sp - 288 <= x < sp - 288 + 184 -> DKBase6a.IMG6A_LO <= x < DKBase6a.IMG6A_HI -> False).
  { intros x Hx Hi. unfold DKBase6a.IMG6A_HI in Hi. lia. }
  assert (HFRap : MemRel.disj_franges (SetDict6aA.RGS S p zp ds) (sp - 288) 184).
  { intros x Hx. apply HAP. lia. }
  assert (HFRb : sp - 288 + 288 <= 2 ^ 47) by lia.
  assert (HFR : rng RNG (sp - 288) 184) by (eapply rng_sub; [exact P2 | lia | lia]).
  pose proof FR as FRu. unfold asdA_fwframe in FRu.
  assert (HFRm : MemRel.mapped m (sp - 288) 184).
  { pose proof (A_zallocA.cells_mapped m _ _ FRu ltac:(lia)) as M1. cbn [cells_size csize Nat.add] in M1.
    intros x Hx. apply M1. lia. }
  pose proof FRu as FRs.
  apply rw_split1 in FRs. destruct FRs as (F0 & FRs). apply rw_split1 in FRs. destruct FRs as (F32 & FRs).
  apply rw_split1 in FRs. destruct FRs as (F40 & FRs). apply rw_split1 in FRs. destruct FRs as (F48 & FRs).
  apply rw_split1 in FRs. destruct FRs as (F56 & FRs). apply rw_split1 in FRs. destruct FRs as (F64 & FRs).
  apply rw_split1 in FRs. destruct FRs as (F72 & FRs). apply rw_split1 in FRs. destruct FRs as (F80 & FRs).
  apply rw_split1 in FRs. destruct FRs as (F88 & FRs). apply rw_split1 in FRs. destruct FRs as (F96 & FRs).
  apply rw_split1 in FRs. destruct FRs as (F104 & FRs). apply rw_split1 in FRs. destruct FRs as (F112 & FRs).
  apply rw_split1 in FRs. destruct FRs as (F120 & FRs). apply rw_split1 in FRs. destruct FRs as (F160 & FRs).
  apply rw_split1 in FRs. destruct FRs as (F168 & FRs). apply rw_split1 in FRs. destruct FRs as (F176 & FRsv).
  cbn [csize] in F32, F40, F48, F56, F64, F72, F80, F88, F96, F104, F112, F120, F160, F168, F176, FRsv.
  assert (H160 : MemRel.cell Segs6a.s6a_segs m (sp - 288 + 160) 8 (DSLayout.p_strm p)).
  { rewrite EPV. pose proof (CBr.rw_cells_C8_cell psegs m _ _ F160) as C. rewrite Z_to_bv_unsigned in C.
    unfold bv_wrap, bv_modulus in C. change (2 ^ Z.of_N 64) with (2 ^ 64) in C.
    rewrite Z.mod_small in C by lia.
    refine (cell_at_eq m _ _ 8 _ _ C). lia. }
  assert (H168 : MemRel.cell Segs6a.s6a_segs m (sp - 288 + 168) 8 S).
  { pose proof (CBr.rw_cells_C8_cell psegs m _ _ F168) as C. rewrite Z_to_bv_unsigned in C.
    unfold bv_wrap, bv_modulus in C. change (2 ^ Z.of_N 64) with (2 ^ 64) in C.
    rewrite Z.mod_small in C by lia.
    refine (cell_at_eq m _ _ 8 _ _ C). lia. }
  assert (H176 : MemRel.cell Segs6a.s6a_segs m (sp - 288 + 176) 8 (S + 172)).
  { pose proof (CBr.rw_cells_C8_cell psegs m _ _ F176) as C. rewrite Z_to_bv_unsigned in C.
    unfold bv_wrap, bv_modulus in C. change (2 ^ Z.of_N 64) with (2 ^ 64) in C.
    rewrite Z.mod_small in C by lia.
    refine (cell_at_eq m _ _ 8 _ _ C). lia. }
  set (regs := mkR (Z_to_bv 64 A_SD_RA_FW) (Z_to_bv 64 (sp - 288)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 8)) y9
                   (Z_to_bv 64 S) a1 a2 a3 y14 y15 y16 y17 (Z_to_bv 64 (S + 172)) (Z_to_bv 64 (shadow_of pv)) y20 y21
                   (Z_to_bv 64 SHB) (Z_to_bv 64 wv) y24 (Z_to_bv 64 (S + 180)) (Z_to_bv 64 (shadow_of (S + 180)))
                   (Z_to_bv 64 (S + 152)) y28 y29 y30 y31).
  assert (O1 : OP.getr regs 1 = ((waddr! (AddrAU.f_deflateSetDictionary + 0x438)) : word))
    by (apply bv_eq; vm_compute; reflexivity).
  assert (O2 : OP.getr regs 2 = SymEx2Expr.zw (sp - 288)) by reflexivity.
  assert (O10 : OP.getr regs 10 = SymEx2Expr.zw S) by reflexivity.
  assert (O22 : OP.getr regs 22 = SymEx2Expr.zw 2147450880) by reflexivity.
  assert (O25 : OP.getr regs 25 = SymEx2Expr.zw (S + 180)) by reflexivity.
  assert (O26 : OP.getr regs 26 = SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880))
    by (change (Z_to_bv 64 (shadow_of (S + 180)) = Z_to_bv 64 ((S + 180) / 2 ^ 3 + 2147450880));
        rewrite shadow_of_div by lia; reflexivity).
  assert (O19 : OP.getr regs 19 = SymEx2Expr.zw (DSLayout.p_strm p / 2 ^ 3 + 2147450880))
    by (rewrite EPV; change (Z_to_bv 64 (shadow_of pv) = Z_to_bv 64 (pv / 2 ^ 3 + 2147450880));
        rewrite shadow_of_div by lia; reflexivity).
  assert (O8 : OP.getr regs 8 = SymEx2Expr.zw (DSLayout.p_strm p + 8)) by (rewrite EPV; reflexivity).
  assert (O18 : OP.getr regs 18 = SymEx2Expr.zw (S + 172)) by reflexivity.
  destruct (@SDD.sd_loopsA (OP.mkFP F fc) m S (sp - 288) p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM
              AsanCalleeFk6a.asan_memcpy_run6aFk_ok AsanCalleeFk6a.asan_memset_run6aFk_ok HUBT HINP
              (ReadBufB6aW.read_buf_run6aF_ok AsanCalleeFk6a.asan_memcpy_run6aFk_ok CkBridgeA.adler32_run6aF_okD
                 CkBridgeA.crc32_run6aF_okD)
              HLFimg HFRimg HFRap HFRb HFR H160 H168 H176 HFRm
              regs O1 O2 O10 O22 O25 O26 O19 O8 O18 L0 HB0 Hq0 Hhw0)
    as (R & m' & RUN & HRI & HK & HW & Hhw & L3 & B2 & B22 & B18 & B30 & B15 & B10 & HTS & B3 & B4).
  set (Y := setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) in *.
  pose proof HRI as (Hz & HAG & GR & Hrom').
  pose proof (FillWinMem.fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0.
  pose proof (FillWinMem.fp_mapZ _ _ _ _ _ _ _ _ _ _ _ HFW) as MZ0.
  assert (MS' : MemRel.mapped m' S 5968) by (intros x Hx; apply GR, MS0, Hx).
  assert (MZ' : MemRel.mapped m' pv 112) by (intros x Hx; apply GR; rewrite <- EPV in Hx; apply MZ0; exact Hx).
  assert (MF' : MemRel.mapped m' (sp - 288) 184) by (intros x Hx; apply GR, HFRm, Hx).
  pose proof (SetDict6aA.SHW_SRI m S (sp - 288) p zp ds ROM HFW HSHW HAM HLFimg HFRimg m' Y HRI) as SH.
  destruct SH as (RTC' & _ & SSS & _ & _ & _ & SSZ & _).
  assert (LFW288 : forall x, sp - 288 <= x < sp - 288 + 288 -> ~ MemRel.in_franges (FillWin6aA.LF S (sp - 288) p ds) x).
  { intros x Hx HL. unfold FillWin6aA.LF in HL. rewrite FillWin6aA.FW_STK_val in HL. cbn [MemRel.in_franges] in HL.
    apply (HAP x Hx). unfold SetDict6aA.RGS, DSLayout.dsl_SIZE, ZSLayout.zsl_SIZE. cbn [MemRel.in_franges]. lia. }
  assert (LFFk : forall x, (sp - 288 + 32 <= x < sp - 288 + 40 \/ sp - 288 + 48 <= x < sp - 288 + 64
                            \/ sp - 288 + 72 <= x < sp - 288 + 120 \/ sp - 288 + 160 <= x < sp - 288 + 288) ->
                 ~ MemRel.in_franges (SetDict6aA.LFF S (sp - 288) p ds) x).
  { intros x Hx HL. unfold SetDict6aA.LFF in HL. cbn [MemRel.in_franges] in HL.
    destruct HL as [HL|[HL|[HL|[HL|HL]]]]; [lia | lia | lia | lia | exact (LFW288 x ltac:(lia) HL)]. }
  assert (T32 : rw_cells psegs m' (sp - 288 + 32) [C8 (Z_to_bv 64 nxt)]) by keep_cell F32 HAG LFFk m m'.
  assert (T48 : rw_cells psegs m' (sp - 288 + 48) [C8 (Z_to_bv 64 avl)]) by keep_cell F48 HAG LFFk m m'.
  assert (T56 : rw_cells psegs m' (sp - 288 + 56) [C8 (Z_to_bv 64 (shadow_of (pv + 8)))]) by keep_cell F56 HAG LFFk m m'.
  assert (T72 : rw_cells psegs m' (sp - 288 + 72) [C8 (Z_to_bv 64 (S + 152))]) by keep_cell F72 HAG LFFk m m'.
  assert (T80 : rw_cells psegs m' (sp - 288 + 80) [C8 (Z_to_bv 64 (shadow_of (S + 48)))]) by keep_cell F80 HAG LFFk m m'.
  assert (T88 : rw_cells psegs m' (sp - 288 + 88) [C8 (Z_to_bv 64 wv)]) by keep_cell F88 HAG LFFk m m'.
  assert (T96 : rw_cells psegs m' (sp - 288 + 96) [C8 (Z_to_bv 64 (S + 48))]) by keep_cell F96 HAG LFFk m m'.
  assert (T104 : rw_cells psegs m' (sp - 288 + 104) [C8 (Z_to_bv 64 (Z.shiftr (S + 5932) 3))])
    by keep_cell F104 HAG LFFk m m'.
  assert (T112 : rw_cells psegs m' (sp - 288 + 112) [C8 (Z_to_bv 64 (S + 5932))]) by keep_cell F112 HAG LFFk m m'.
  assert (T160 : rw_cells psegs m' (sp - 288 + 160) [C8 (Z_to_bv 64 pv)]) by keep_cell F160 HAG LFFk m m'.
  assert (T168 : rw_cells psegs m' (sp - 288 + 168) [C8 (Z_to_bv 64 S)]) by keep_cell F168 HAG LFFk m m'.
  assert (T176 : rw_cells psegs m' (sp - 288 + 176) [C8 (Z_to_bv 64 (S + 172))]) by keep_cell F176 HAG LFFk m m'.
  assert (Tsv : rw_cells psegs m' (sp - 288 + 184)
                  [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
    by keep_cell FRsv HAG LFFk m m'.
  unfold SDC.TSL in HTS. cbn [SetDict6aA.sslots] in HTS. destruct HTS as (S40 & S64 & _).
  rewrite EPV in S40, S64. rewrite <- shadow_of_div in S40 by lia.
  assert (T40 : rw_cells psegs m' (sp - 288 + 40) [C8 (Z_to_bv 64 (shadow_of pv))])
    by (apply rw_of_cell8; [exact S40 | eapply mapped_sub'; [exact MF' | lia | lia] | lia | lia]).
  assert (T64 : rw_cells psegs m' (sp - 288 + 64) [C8 (Z_to_bv 64 (pv + 8))])
    by (apply rw_of_cell8; [exact S64 | eapply mapped_sub'; [exact MF' | lia | lia] | lia | lia]).
  destruct (AsanMemset6a.am_rwc_of_mapped m' (sp - 288) 32 ltac:(eapply mapped_sub'; [exact MF' | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia)) as (jA' & TA).
  destruct (AsanMemset6a.am_rwc_of_mapped m' (sp - 288 + 120) 40 ltac:(eapply mapped_sub'; [exact MF' | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia)) as (jC & TC).
  pose proof Hz as (DSC & _ & _ & _ & ZSC & _).
  pose proof ZSC as ZN. apply ZSLayout.zsl_next_in in ZN. pose proof ZSC as ZA. apply ZSLayout.zsl_avail_in in ZA.
  rewrite EPV, Z.add_0_r in ZN. rewrite EPV in ZA.
  pose proof DSC as C48. apply DSLayout.dsl_wrap in C48.
  pose proof DSC as C152. apply DSLayout.dsl_block_start in C152.
  pose proof DSC as C160. apply DSLayout.dsl_match_length in C160.
  pose proof DSC as C168. apply DSLayout.dsl_match_available in C168.
  pose proof DSC as C172. apply DSLayout.dsl_strstart in C172.
  pose proof DSC as C176. apply DSLayout.dsl_match_start in C176.
  pose proof DSC as C180. apply DSLayout.dsl_lookahead in C180.
  pose proof DSC as C184. apply DSLayout.dsl_prev_length in C184.
  pose proof DSC as C5932. apply DSLayout.dsl_insert in C5932.
  change psegs with Segs6a.s6a_segs.
  replace (Z_to_bv 64 AddrAU.f_fill_window) with ((waddr! AddrAU.f_fill_window) : word)
    by (apply bv_eq; vm_compute; reflexivity).
  fold regs.
  eapply (evtF_of_mstepsF_mkR Segs6a.s6a_segs RNG Q regs F _ _ fc m m' (seg_rom Segs6a.s6a_segs) R);
    [apply RF.rfull_mkR | exact RUN |].
  intros z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30
         z31 ER.
  subst R.
  change (z2 = Z_to_bv 64 (sp - 288)) in B2. change (z22 = Z_to_bv 64 2147450880) in B22.
  change (z18 = Z_to_bv 64 (S + 172)) in B18. change (z30 = Z_to_bv 64 ((S + 180) / 2 ^ 3 + 2147450880)) in B30.
  change (z15 = Z_to_bv 64 (ds_lookahead Y)) in B15.
  change (z3 = y3) in B3. change (z4 = y4) in B4.
  subst z2 z3 z4 z15 z18 z22 z30.
  replace ((S + 180) / 2 ^ 3 + 2147450880) with (shadow_of (S + 180)) by (rewrite shadow_of_div by lia; reflexivity).
  lazymatch goal with |- context [if ?c then ?a else ?b] =>
    replace (if c then a else b) with (Z_to_bv 64 (asd_exit ds))
      by (unfold asd_exit; destruct c; apply bv_eq; vm_compute; reflexivity)
  end.
  apply (K m' jA' jC z1 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z16 z17 z19 z20 z21 z23 z24 z25 z26 z27 z28 z29 z31).
  - exact (A_dkitF.stk_wmonoA m m' lo (sp - 288) ST G16 (SKA.wmono_grow psegs m m' GR)).
  - exact (proj2 ROM_local m' Hrom').
  - exact RTC'.
  - unfold asdA_tframe.
    apply rw_cons; [exact TA|].
    apply rw_cons; [eapply rw_at_eq; [| exact T32]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T40]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T48]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T56]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T64]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T72]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T80]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T88]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T96]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T104]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T112]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact TC]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T160]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T168]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| exact T176]; cbn [csize]; lia|].
    eapply rw_at_eq; [| exact Tsv]; cbn [csize]; lia.
  - apply rw_cons; [apply rw_of_cell8; [exact ZN | eapply mapped_sub'; [exact MZ' | lia | lia] | lia | lia]|].
    eapply rw_at_eq; [| apply rw_of_cell4; [exact ZA | eapply mapped_sub'; [exact MZ' | lia | lia] | lia | lia]];
      cbn [csize]; lia.
  - apply rw_of_cell4; [exact C48 | eapply mapped_sub'; [exact MS' | lia | lia] | lia | lia].
  - apply rw_cons; [apply rw_of_cell8; [exact C152 | eapply mapped_sub'; [exact MS' | lia | lia] | lia | lia]|].
    eapply rw_at_eq; [| apply rw_of_cell4; [exact C160 | eapply mapped_sub'; [exact MS' | lia | lia] | lia | lia]];
      cbn [csize]; lia.
  - apply rw_cons; [apply rw_of_cell4; [exact C168 | eapply mapped_sub'; [exact MS' | lia | lia] | lia | lia]|].
    apply rw_cons; [eapply rw_at_eq; [| apply rw_of_cell4; [exact C172 | eapply mapped_sub'; [exact MS' | lia | lia]
                                                            | lia | lia]]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| apply rw_of_cell4; [exact C176 | eapply mapped_sub'; [exact MS' | lia | lia]
                                                            | lia | lia]]; cbn [csize]; lia|].
    apply rw_cons; [eapply rw_at_eq; [| apply rw_of_cell4; [exact C180 | eapply mapped_sub'; [exact MS' | lia | lia]
                                                            | lia | lia]]; cbn [csize]; lia|].
    eapply rw_at_eq; [| apply rw_of_cell4; [exact C184 | eapply mapped_sub'; [exact MS' | lia | lia] | lia | lia]];
      cbn [csize]; lia.
  - apply rw_of_cell4; [exact C5932 | eapply mapped_sub'; [exact MS' | lia | lia] | lia | lia].
  - rewrite <- EPV. exact SSZ.
  - exact SSS.
  - unfold asd_out. split; [exact Hz|]. split; [exact HAG|]. split; [exact GR|]. split; [exact Hrom'|].
    split; [exact HK|]. split; [exact HW|]. split; [exact Hhw | exact L3].
  - intros H3. destruct (B10 H3) as (B10a & B1).
    change (z10 = Z_to_bv 64 (DSLayout.p_strm p)) in B10a. change (z1 = Z_to_bv 64 S) in B1.
    rewrite EPV in B10a. split; [exact B1 | exact B10a].
Qed.

End Proof.
