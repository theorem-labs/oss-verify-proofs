(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState ZApiMisc DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZSerPub.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr Frame InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm H_serbytes H_seru32 H_serstr U_serkitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmtDU ZdStmt2DU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma udpend_errSU : forall ds rc p b, deflatePending14_m ds = (rc, p, b) -> rc = Z_STREAM_ERROR -> p = 0 /\ b = 0.
Proof.
  intros ds rc p b E R. unfold deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  destruct (negb _); injection E as <- <- <-; subst; cbv in R; discriminate R.
Qed.

Definition SERWU : Z := AddrUS.d_ser_win.

 
Lemma zx32_smallSU : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  f_equal. rewrite (Z.mod_small v (2^64)) by lia. apply Z.mod_small. exact Hv.
Qed.

 
Lemma ser_pending_eqSU : forall p q r, ZSerPub.ser_pending (p, q, r) = DslState.ser_i64 p ++ DslState.ser_u32 q ++ DslState.ser_i64 r.
Proof. reflexivity. Qed.
Lemma ser_window_okSU : forall dd, zlength dd <= 32768 -> DslZlib.ser_window (0, dd) = DslState.ser_u32 (zlength dd) ++ dd.
Proof. intros dd H. unfold DslZlib.ser_window. replace (zlength dd <=? 32768) with true by (symmetry; apply Z.leb_le; exact H). reflexivity. Qed.
Lemma ser_window_bigSU : forall dd, 32768 < zlength dd -> DslZlib.ser_window (0, dd) = DslState.ser_u32 4294967295.
Proof. intros dd H. unfold DslZlib.ser_window. replace (zlength dd <=? 32768) with false by (symmetry; apply Z.leb_gt; exact H). reflexivity. Qed.
Lemma ser_window_errSU : forall rc dd, rc <> 0 -> DslZlib.ser_window (rc, dd) = DslState.ser_u32 4294967295.
Proof. intros rc dd H. unfold DslZlib.ser_window. replace (rc =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact H). reflexivity. Qed.
Lemma map_unsigned_bytesSU : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  induction l as [|c l IH]; intros FA; [reflexivity|]. inversion FA as [|? ? Hc Hl]; subst.
  unfold to_bytes in *. cbn [map]. rewrite IH by exact Hl. f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. lia.
Qed.

Section KDT.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis PND : deflatePending_stmtU srep_def.
  Hypothesis BND : deflateBound_stmtU srep_def trep.
  Hypothesis GDU : deflateGetDictionary_stmtU srep_def.

  

  Definition kd_postSU (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (ra : word)
      (SPF lo A : Z) (s out : list Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc ra) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc'
      /\ munch [(lo, SPF); (A, A + 20); (SERWU, SERWU + 32768)] m m' /\ wmono psegsUS m m'
      /\ mem_inv psegsUS m' /\ stk psegsUS m' lo SPF
      /\ (exists jw : list byte, rw_cells psegsUS m' SERWU [CB (Z.to_nat 32768) jw])
      /\ scells m' A (s ++ out).

   
  Ltac xkdT mo mn MU WM :=
    repeat match goal with
    | H : mem_inv psegsUS mo |- _ => clear H
    | H : scells mo _ _ |- _ => clear H
    | H : rw_cells psegsUS mo _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => clear H
    | H : stk psegsUS mo ?l ?hh |- _ =>
        first [ let T := fresh "STx" in
                assert (T : stk psegsUS mn l hh) by (eapply stk_transport_disjoint; [exact H| exact MU| exact WM| cbn; unfold SERWU in *; lia]); clear H
              | clear H ]
    | H : rw_cells psegsUS mo ?X ?cs |- _ =>
        first [ let T := fresh "RC" in
                assert (T : rw_cells psegsUS mn X cs)
                  by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; unfold SERWU in *; lia]); clear H
              | clear H ]
    | H : srep_def mo ?L ?HA ?pv ?z ?ds |- _ =>
        first [ let T := fresh "SR" in
                assert (T : srep_def mn L HA pv z ds)
                  by (eapply srep_def_frame; [exact H|]; intros a Ha; apply MU;
                      match goal with FP : forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < ?l0 |- _ =>
                        pose proof (FP a Ha) as Hal; rewrite wa_unsigned by lia; cbn; unfold SERWU in *; lia end); clear H
              | clear H ]
    | H : trep mo ?t ?LA ?HA |- _ =>
        first [ let T := fresh "TRx" in
                assert (T : trep mn t LA HA)
                  by (eapply trep_frame; [exact H|]; intros a Ha; apply MU;
                      match goal with TF : forall a, tfp t LA HA a -> 0 <= a < ?l0 |- _ =>
                        pose proof (TF a Ha) as Hal; rewrite wa_unsigned by lia; cbn; unfold SERWU in *; lia end); clear H
              | clear H ]
    end.

   
  Ltac macc3 MU WM :=
    match type of MU with munch _ ?mo ?mn =>
    match goal with
    | MUA : munch [(?a, ?b); (?c, ?d); (?e, ?f)] ?m0 mo, WMA : wmono psegsUS ?m0 mo |- _ =>
        let T1 := fresh "MUA" in let T2 := fresh "WMA" in
        assert (T1 : munch [(a, b); (c, d); (e, f)] m0 mn)
          by (eapply munch_trans; [exact MUA| eapply munch_weaken; [| exact MU]]; unfold sub_fp; cbn [outside app];
              intros ? HX; decompose [and] HX; repeat split; try exact I; unfold SERWU in *; lia);
        assert (T2 : wmono psegsUS m0 mn) by (eapply wmono_trans; [exact WMA| exact WM]);
        clear MUA WMA MU WM
    end end.

   
  Ltac u32T SP off :=
    eapply evt_cut;
    [ eapply (dsl_ser_u32_spec SP);
        [assumption| eassumption| lia| assumption| first [vm_compute; reflexivity| reflexivity]| assumption| assumption| assumption
        | first [right; lia| left; lia]| sc_exactdSU] |];
    let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
    let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
    intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
    unfold scells in SCn;
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + off))) by (cbn; lia);
    match type of MUn with munch _ ?mo _ => xkdT mo mN MUn WMn end;
    macc3 MUn WMn.

   
  Ltac scT MU WM :=
    match type of MU with munch _ ?mo ?mn =>
    match goal with H : rw_cells psegsUS mo ?X [C8 (Z_to_bv 64 (fnv64 ?l)); ?c2; ?c3] |- _ =>
      let T := fresh "SCt" in
      assert (T : rw_cells psegsUS mn X [C8 (Z_to_bv 64 (fnv64 l)); c2; c3])
        by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; unfold SERWU in *; lia]); clear H
    end end.

  

  Ltac kd_epi SPF :=
    zstep; zstep; zstep; zstep; zstep; zstep; zstep;
    match goal with D : rw_cells psegsUS ?mm (SPF + -64) [C4 _], S0 : stk psegsUS ?mm ?lo (SPF + -64) |- _ => release_frame D S0 (SPF + -60) end;
    match goal with D : rw_cells psegsUS ?mm (SPF + -60) [CB 8 _], S0 : stk psegsUS ?mm ?lo (SPF + -60) |- _ => release_frame D S0 (SPF + -52) end;
    match goal with D : rw_cells psegsUS ?mm (SPF + -52) [C4 _], S0 : stk psegsUS ?mm ?lo (SPF + -52) |- _ => release_frame D S0 (SPF + -48) end;
    match goal with D : rw_cells psegsUS ?mm (SPF + -48) [C4 _], S0 : stk psegsUS ?mm ?lo (SPF + -48) |- _ => release_frame D S0 (SPF + -44) end;
    match goal with D : rw_cells psegsUS ?mm (SPF + -44) _, S0 : stk psegsUS ?mm ?lo (SPF + -44) |- _ => release_frame D S0 SPF end;
    zstep; apply evt_done; unfold kd_postSU; do 16 eexists;
    split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|];
    split; [eassumption|].

   
  Ltac win_recast dd :=
    match goal with D : rw_cells psegsUS ?mc SERWU [CB (length dd) (to_bytes dd); CB ?k ?jk] |- _ =>
      pose proof (rw_cells_merge psegsUS mc SERWU [] [CB (length dd) (to_bytes dd); CB k jk] [] D) as WM32;
      cbn [app] in WM32;
      exists (cells_bytes [CB (length dd) (to_bytes dd); CB k jk]);
      replace (Z.to_nat 32768) with (cells_size [CB (length dd) (to_bytes dd); CB k jk])
        by (cbn [cells_size csize]; unfold zlength in *; lia);
      exact WM32
    end.

   
  Lemma kd_tail_dictSU :
    forall (d : DS) (L : N -> option block) (HA : Z -> option Z) (t : DslZlibS.zt) (LA : list block) (SPF lo A pv : Z) (z : zstrm)
      (ds : deflate_state) (s : list Z) (m0 m : mem) (junk : list byte) (F : bvmap 5 word) (fc : bv 32) (j1 j2 : list byte)
      (r1 r8 r9 r18 r19 x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (LOSP : lo + 16384 + 128 <= SPF) (A16 : SPF mod 16 = 0) (SPH : SPF <= 2 ^ 64) (FRM : frm0 fc)
      (R1E : bv_unsigned r1 mod 2 = 0) (A8 : A mod 8 = 0) (A0 : 0 < A) (AB64 : A + 24 <= 2 ^ 64) (ASP : SPF <= A)
      (TRL : forall a : Z, tfp t LA HA a -> 0 <= a < lo)
      (GZN : ds_gzhead ds <> 0 -> (forall l : list Z, gzh_name (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l) /\ forall l : list Z, gzh_comment (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
      (FPLO : forall a : Z, DslSpec.LibRepP.fp_strm pv a \/ DslSpec.LibRepP.fp_blks L (def_blks ds) a -> 0 <= a < lo)
      (BLKLO : forall (b : N) (blk : block), L b = Some blk -> blk_addr blk + blk_size blk <= lo) (SW0 : 0 < SERWU)
      (SWLO : SERWU + 32768 <= lo)
      (SWAP : forall a : Z, SERWU <= a < SERWU + 32768 -> ~ DslSpec.LibRepP.fp_strm pv a /\ ~ DslSpec.LibRepP.fp_blks L (def_blks ds) a)
      (W13 : ds_strstart ds + ds_lookahead ds <= ds_high_water ds) (LO0 : 0 <= lo) (AL64 : (SPF + -64) mod 16 = 0)
      (prc pend bits : Z) (EPD : deflatePending14_m ds = (prc, pend, bits))
      (x x0 x2 x8 x9 x19 x32 x33 x34 x35 x36 x37 x38 x39 : word) (fc1 : bv 32) (m1 : mem) (FRM1 : frm0 fc1)
      (PR1 : - 2 ^ 31 <= prc < 2 ^ 31) (PB1 : 0 <= pend < 2 ^ 32) (BR1 : - 2 ^ 31 <= bits < 2 ^ 31)
      (x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 : word) (mk : mem) (x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 : word) (mk0 : mem)
      (x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 : word) (mk1 : mem) (x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 : word) (mk2 : mem)
      (x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 : word) (mk3 : mem)
      (x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 : word) (fc2 : bv 32) (m2 : mem) (FRM2 : frm0 fc2)
      (BRG2 : 0 <= deflateBound_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds 0 < 2 ^ 64)
      (x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 : word) (mk4 : mem)
      (x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 : word) (mk5 : mem) (MI0 : mem_inv psegsUS mk5)
      (ST0 : stk psegsUS mk5 lo (SPF + -64))
      (SCx : scells mk5 A ((((s ++ DslState.ser_i64 prc) ++ DslState.ser_u32 pend) ++ DslState.ser_i64 bits) ++ DslState.ser_u64 (deflateBound_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds 0)))
      (RC5 : rw_cells psegsUS mk5 (SPF + -64) [C4 (Z_to_bv 64 pend)])
      (RC4 : rw_cells psegsUS mk5 (SPF + -48) [C4 (Z_to_bv 64 bits)])
      (RC : rw_cells psegsUS mk5 (SPF + -44) [CB 3 j2; C1 (Z_to_bv 8 68); C8 r19; C8 r18; C8 r9; C8 r8; C8 r1])
      (RC0 : rw_cells psegsUS mk5 (SPF + -52) [C4 z64]) (RC1 : rw_cells psegsUS mk5 (SPF + -60) [CB 8 j1])
      (RC2 : rw_cells psegsUS mk5 SERWU [CB (Z.to_nat 32768) junk]) (SR : srep_def mk5 L HA pv z ds) (TRx : trep mk5 t LA HA)
      (MUA0 : munch [(lo, SPF); (A, A + 20); (SERWU, SERWU + 32768)] m0 mk5) (WMA0 : wmono psegsUS m0 mk5),
    evt psegsUS (kd_postSU x3 x4 r8 r9 r18 r19 x20 x21 x22 x23 x24 x25 x26 x27 F r1 SPF lo A s (ZSerPub.ser_pending (prc, pend, bits) ++ DslState.ser_u64 (deflateBound_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds 0) ++ DslZlib.ser_window (deflateGetDictionary_m ds)) m0) (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_dsl_serialize + 0x2a0))) (Z_to_bv 64 (SPF + -64)) x3 x4 x114 x115 x116 (Z_to_bv 64 A) (Z_to_bv 64 pv) (Z_to_bv 64 A) x117 x118 x119 x120 x121 x122 x123 (Z_to_bv 64 (deflateBound_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds 0)) r19 x20 x21 x22 x23 x24 x25 x26 x27 x100 x101 x102 x103) F (Z_to_bv 64 (addr! (AddrUS.f_dsl_serialize + 0x2a0))) fc2 None mk5 (seg_rom psegsUS)).
  Proof using srep_def_frame trep_frame PND BND GDU.
    intros d L HA t LA SPF lo A pv z ds s m0 m junk F fc j1 j2 r1 r8 r9 r18 r19 x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
      x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LOSP A16 SPH FRM R1E A8 A0 AB64 ASP TRL GZN FPLO BLKLO SW0 SWLO SWAP W13
      LO0 AL64 prc pend bits EPD x x0 x2 x8 x9 x19 x32 x33 x34 x35 x36 x37 x38 x39 fc1 m1 FRM1 PR1 PB1 BR1 x40 x41 x42 x43 x44 x45
      x46 x47 x48 x49 mk x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 mk0 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 mk1 x70 x71 x72 x73
      x74 x75 x76 x77 x78 x79 mk2 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 mk3 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101
      x102 x103 fc2 m2 FRM2 BRG2 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 mk4 x114 x115 x116 x117 x118 x119 x120 x121
      x122 x123 mk5 MI0 ST0 SCx RC5 RC4 RC RC0 RC1 RC2 SR TRx MUA0 WMA0.
    unfold scells in SCx.

     
    zstep. zstep. zstep. zstep. zstep.
    destruct (deflateGetDictionary_m ds) as [rcv dd] eqn:EGD.
    match goal with MIc : mem_inv psegsUS ?mc, FRc : frm0 ?fcc |- _ =>
      eapply evt_cut;
      [ eapply (GDU L HA mc F fcc) with (lo := lo) (pv := pv) (dp := SERWU) (lp := SPF + -52) (dcap := 32768) (z := z) (ds := ds)
                                       (junk := junk) (jl := Z_to_bv 64 0) | ] end.
     
    1: match goal with H : srep_def _ _ _ _ _ _ |- _ => exact H end.
    1: unfold zd_pre; rewrite !unsigned_lit by lia;
       split; [match goal with H : mem_inv psegsUS _ |- _ => exact H end|];
       split; [match goal with H : stk psegsUS _ lo (SPF + -64) |- _ => exact H end|];
       split; [unfold ZD_STACK_U; lia|]; split; [exact AL64|];
       split; [vm_compute; reflexivity| match goal with H : frm0 _ |- _ => exact H end].
    1: unfold stk_apart, strm_ivls, blk_ivls; rewrite unsigned_lit by lia; apply Forall_cons;
       [ right; cbn [snd]; unfold ZSTRM_SIZE; pose proof (FPLO (pv + 111) ltac:(left; unfold fp_strm; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112; lia)); lia
       | apply Forall_forall; intros iv Hiv; apply in_flat_map in Hiv; destruct Hiv as (b & Hb & Hiv);
         destruct (L b) as [blk|] eqn:EL; [destruct Hiv as [<-|[]]| destruct Hiv]; right; cbn [snd];
         exact (BLKLO b blk EL) ].
    1: match goal with H : rw_cells psegsUS _ SERWU _ |- _ => exact H end.
    1: lia.
    1: exact SW0.
    1: match goal with H : rw_cells psegsUS _ (SPF + -52) [C4 _] |- _ => exact H end.
    1: clear - A16; Z.div_mod_to_equations; lia.
    1: right; unfold SERWU in *; lia.
    1: rewrite unsigned_lit by lia; lia.
    1: intros a [Ha|Ha]; [exact (SWAP a Ha)| split; intros X;
         [ unfold fp_strm in X; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112 in X; pose proof (FPLO a (or_introl X)); lia
         | pose proof (FPLO a (or_intror X)); lia ]].
    1: right; unfold SERWU in *; lia.
    1: exact W13.
    cbv beta. intros ms3 PO3. rewrite EGD in PO3.
    destruct PO3 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc3 & m3 & -> & FRM3 & RCR & MU3 & WM3 & MI3 & ST3
                     & SR3 & LP3 & DL3 & DB3 & (junk3 & DW3)).
    rewrite !unsigned_lit in MU3, ST3 by lia.
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x2b4))) by (cbn; lia).
    scT MU3 WM3. match type of MU3 with munch _ ?mo _ => xkdT mo m3 MU3 WM3 end. macc3 MU3 WM3.
     
    match goal with D : rw_cells psegsUS m3 SERWU [CB (length dd) (to_bytes dd); CB ?k ?jk] |- _ =>
      pose proof (rw_cells_merge psegsUS m3 SERWU [] [CB (length dd) (to_bytes dd); CB k jk] [] D) as WM32;
      cbn [app] in WM32;
      assert (DWc : rw_cells psegsUS m3 SERWU [CB (Z.to_nat 32768) (cells_bytes [CB (length dd) (to_bytes dd); CB k jk])])
        by (replace (Z.to_nat 32768) with (cells_size [CB (length dd) (to_bytes dd); CB k jk])
              by (cbn [cells_size csize]; unfold zlength in *; lia); exact WM32);
      clear WM32 D
    end.
     
    zstep.
    destruct (Z.eqb_spec rcv 0) as [R0|RN].
    - subst rcv. br_f B0. try clear B0.
      replace (if 0 =? Z_OK then Z_to_bv 64 (zlength dd) else Z_to_bv 64 0) with (Z_to_bv 64 (zlength dd)) in LP3 by reflexivity.
       
      zstep. zstep. zstep.
       
      assert (ZL0 : 0 <= zlength dd) by exact (Zle_0_nat _).
      try rewrite (sx32_small (zlength dd)) by lia.
      br_f B0. try clear B0.
      {  
         
        zstep. zstep. u32T (SPF + -64) 0x2cc. u32gdSU (zlength dd).
         
        zstep. zstep. zstep. zstep. zstep. zstep.
        match goal with D : rw_cells psegsUS ?mc SERWU [CB _ (cells_bytes [CB (length dd) (to_bytes dd); CB ?k ?jk])] |- _ =>
          pose proof D as [[_ BYW] _];
          cbn [cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes] in BYW; rewrite ?app_nil_r in BYW;
          apply bytes_at_app in BYW; destruct BYW as [DWB _] end.
        rewrite (zx32_smallSU (zlength dd)) by lia.
        match goal with MIc : mem_inv psegsUS ?mc |- _ =>
          eapply evt_cut;
          [ eapply (dsl_ser_bytes_spec A SERWU (zlength dd) _ (to_bytes dd) mc F);
              [ exact A8| exact A0| exact AB64| exact DWB
              | unfold SERWU in *; lia| unfold to_bytes, zlength; rewrite length_map; reflexivity| unfold SERWU in *; lia
              | exact MIc| sc_exactdSU] | ] end.
        intros ms5 PO5. destruct PO5 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & m5 & -> & MU5 & WM5 & MI5 & SC5).
        unfold scells in SC5. rewrite (map_unsigned_bytesSU dd DB3) in SC5.
        rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x384))) by (cbn; lia).
        clear DWB.
        match type of MU5 with munch _ ?mo _ => xkdT mo m5 MU5 WM5 end. macc3 MU5 WM5.
         
        zstep. kd_epi SPF.
        split; [match goal with H : rw_cells psegsUS _ SERWU [CB (Z.to_nat 32768) ?jw] |- _ => exists jw; exact H end|].
        unfold scells. rewrite ser_pending_eqSU, (ser_window_okSU dd DL3). rewrite <- !app_assoc.
        rewrite <- !app_assoc in SC5. exact SC5. }
    -  
      assert (KE : bv_eqb (Z_to_bv 64 rcv) z64 = false).
      { unfold bv_eqb. apply Z.eqb_neq. replace (bv_unsigned z64) with 0 by reflexivity.
        rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
        Z.div_mod_to_equations; lia. }
      rewrite KE. cbn [negb].
       
      zstep. zstep. zstep. u32T (SPF + -64) 0x448. u32gdSU 4294967295.
      kd_epi SPF.
      split; [match goal with H : rw_cells psegsUS _ SERWU [CB (Z.to_nat 32768) ?jw] |- _ => exists jw; exact H end|].
      unfold scells. rewrite ser_pending_eqSU, (ser_window_errSU rcv dd RN). rewrite <- !app_assoc.
      match goal with H : rw_cells psegsUS _ A [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => rewrite <- !app_assoc in H; exact H end.
  Qed.

  Lemma kd_tailSU : forall (d : DS) (L : N -> option block) (HA : Z -> option Z) (t : DslZlibS.zt) (LA : list block)
      (SPF lo A pv : Z) (z : zstrm) (ds : deflate_state) (s : list Z) (m0 m : mem) (junk : list byte) (F : bvmap 5 word) (fc : bv 32)
      (j1 j2 : list byte) (r1 r8 r9 r18 r19 : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SPF + -64) -> lo + ZD_STACK_U + 128 <= SPF -> SPF mod 16 = 0 -> SPF <= 2^64 ->
    frm0 fc -> bv_unsigned r1 mod 2 = 0 ->
    A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> SPF <= A ->
    rw_cells psegsUS m (SPF + -64) [C4 (Z_to_bv 64 0); CB 8 j1; C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 3 j2; C1 (Z_to_bv 8 68);
                                    C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    scells m A s ->
    srep_def m L HA pv z ds -> trep m t LA HA -> (forall a, tfp t LA HA a -> 0 <= a < lo) ->
    (ds_gzhead ds <> 0 -> (forall l, gzh_name (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
                          /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)) ->
    (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < lo) ->
    (forall b blk, L b = Some blk -> blk_addr blk + blk_size blk <= lo) ->
    rw_cells psegsUS m SERWU [CB (Z.to_nat 32768) junk] -> 0 < SERWU -> SERWU + 32768 <= lo ->
    (forall a, SERWU <= a < SERWU + 32768 -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
    munch [(lo, SPF); (A, A + 20); (SERWU, SERWU + 32768)] m0 m -> wmono psegsUS m0 m ->
    ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->
    evt psegsUS (kd_postSU x3 x4 r8 r9 r18 r19 x20 x21 x22 x23 x24 x25 x26 x27 F r1 SPF lo A s
                   (ZSerPub.ser_pending (deflatePending14_m ds)
                    ++ DslState.ser_u64 (deflateBound_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds 0)
                    ++ DslZlib.ser_window (deflateGetDictionary_m ds)) m0)
      (MS (mkR x1 (Z_to_bv 64 (SPF + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 r19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrUS.f_dsl_serialize + 0x224))) fc None m (seg_rom psegsUS)).
  Proof using srep_def_frame trep_frame PND BND GDU.
    intros until x31. intros MI ST LOSP A16 SPH FRM R1E A8 A0 AB64 ASP FR SC SREP TR TRL GZN FPLO BLKLO SW SW0 SWLO SWAP MUA WMA W13.
    unfold scells in SC. unfold ZD_STACK_U in LOSP.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL64 : (SPF + -64) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
     
    pose proof (proj1 (rw_cells_app psegsUS m (SPF + -64) [C4 (Z_to_bv 64 0)] _) FR) as [FP FRa]; clear FR.
    cbn [cells_size csize Nat.add] in FRa. replace (SPF + -64 + Z.of_nat 4) with (SPF + -60) in FRa by lia.
    pose proof (proj1 (rw_cells_app psegsUS m (SPF + -60) [CB 8 j1] _) FRa) as [F0 FRb]; clear FRa.
    cbn [cells_size csize Nat.add] in FRb. replace (SPF + -60 + Z.of_nat 8) with (SPF + -52) in FRb by lia.
    pose proof (proj1 (rw_cells_app psegsUS m (SPF + -52) [C4 (Z_to_bv 64 0)] _) FRb) as [FD FRc]; clear FRb.
    cbn [cells_size csize Nat.add] in FRc. replace (SPF + -52 + Z.of_nat 4) with (SPF + -48) in FRc by lia.
    pose proof (proj1 (rw_cells_app psegsUS m (SPF + -48) [C4 (Z_to_bv 64 0)] _) FRc) as [FB FRr]; clear FRc.
    cbn [cells_size csize Nat.add] in FRr. replace (SPF + -48 + Z.of_nat 4) with (SPF + -44) in FRr by lia.

     
    destruct (deflatePending14_m ds) as [[prc pend] bits] eqn:EPD.
    zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (PND d L HA m F fc) with (lo := lo) (pv := pv) (pendc := SPF + -64) (bitsc := SPF + -48) (z := z) (ds := ds)
                                      (jp := Z_to_bv 64 0) (jb := Z_to_bv 64 0);
        [ exact SREP | exact MI | rewrite unsigned_lit by lia; exact ST | rewrite unsigned_lit by lia; unfold ZD_STACK_U; lia
        | rewrite unsigned_lit by lia; exact AL64 | vm_compute; reflexivity | exact FRM | exact FP | exact FB
        | clear - A16; Z.div_mod_to_equations; lia | clear - A16; Z.div_mod_to_equations; lia
        | rewrite unsigned_lit by lia; lia | rewrite unsigned_lit by lia; lia | lia
        | intros a Ha; split; intros X;
            [ unfold fp_strm in X; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112 in X; pose proof (FPLO a (or_introl X)); lia
            | pose proof (FPLO a (or_intror X)); lia ] ]. }
    cbv beta. intros ms1 PO1. rewrite EPD in PO1.
    destruct PO1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc1 & m1 & -> & FRM1 & PR1 & PB1 & BR1 & MU1 & WM1 & MI1 & ST1 & PC1 & BC1).
    rewrite !unsigned_lit in MU1, ST1 by lia.
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x234))) by (cbn; lia).
    assert (PC1' : rw_cells psegsUS m1 (SPF + -64) [C4 (Z_to_bv 64 pend)]).
    { destruct (Z.eqb_spec prc Z_STREAM_ERROR) as [E|E]; [| exact PC1].
      destruct (udpend_errSU ds prc pend bits EPD E) as [-> _]. exact PC1. }
    assert (BC1' : rw_cells psegsUS m1 (SPF + -48) [C4 (Z_to_bv 64 bits)]).
    { destruct (Z.eqb_spec prc Z_STREAM_ERROR) as [E|E]; [| exact BC1].
      destruct (udpend_errSU ds prc pend bits EPD E) as [_ ->]. exact BC1. }
    clear PC1 BC1 FP FB.
    scT MU1 WM1. xkdT m m1 MU1 WM1. macc3 MU1 WM1.

     
    zstep. zstep. zstep. zstep. u32T (SPF + -64) 0x244. zstep. zstep. zstep. u32T (SPF + -64) 0x250.
    i64dSU prc.
     
    zstep. zstep. zstep. u32T (SPF + -64) 0x25c. u32gdSU pend.
     
    zstep. zstep. zstep. zstep. u32T (SPF + -64) 0x26c. zstep. zstep. zstep. u32T (SPF + -64) 0x278.
    i64dSU bits.

     
    zstep. zstep. zstep.
    match goal with MIc : mem_inv psegsUS ?mc, SRc : srep_def ?mc _ _ _ _ _, TRc : trep ?mc _ _ _, STc : stk psegsUS ?mc lo (SPF + -64) |- _ =>
      eapply evt_cut;
      [ eapply (BND d L HA LA t mc F) with (lo := lo) (pv := pv) (slen := 0) (z := z) (ds := ds);
          [ exact SRc | exact TRc | exact GZN | exact MIc | rewrite unsigned_lit by lia; exact STc
          | rewrite unsigned_lit by lia; unfold ZD_STACK_U; lia | rewrite unsigned_lit by lia; exact AL64 | vm_compute; reflexivity
          | eassumption | lia ] | ] end.
    cbv beta. intros ms2 PO2.
    destruct PO2 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc2 & m2 & -> & FRM2 & BRG2 & MU2 & WM2 & MI2 & ST2).
    rewrite !unsigned_lit in MU2, ST2 by lia.
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x284))) by (cbn; lia).
    scT MU2 WM2. match type of MU2 with munch _ ?mo _ => xkdT mo m2 MU2 WM2 end. macc3 MU2 WM2.

     
    zstep. zstep. zstep. zstep. u32T (SPF + -64) 0x294. zstep. zstep. zstep. u32T (SPF + -64) 0x2a0.
    u64dSU (deflateBound_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds 0).
    exact (kd_tail_dictSU d L HA t LA SPF lo A pv z ds s m0 m junk F fc j1 j2 r1 r8 r9 r18 r19 x1 x3 x4 x5 x6 x7 x10 x11 x12 x13
      x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LOSP A16 SPH FRM R1E A8 A0 AB64 ASP TRL GZN FPLO BLKLO
      SW0 SWLO SWAP W13 LO0 AL64 prc pend bits EPD x x0 x2 x8 x9 x19 x32 x33 x34 x35 x36 x37 x38 x39 fc1 m1 FRM1 PR1 PB1 BR1 x40
      x41 x42 x43 x44 x45 x46 x47 x48 x49 mk x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 mk0 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69
      mk1 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 mk2 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 mk3 x90 x91 x92 x93 x94 x95 x96 x97
      x98 x99 x100 x101 x102 x103 fc2 m2 FRM2 BRG2 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 mk4 x114 x115 x116 x117 x118
      x119 x120 x121 x122 x123 mk5 MI0 ST0 SCx RC5 RC4 RC RC0 RC1 RC2 SR TRx MUA0 WMA0).
  Qed.
End KDT.
