(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_ksiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA A_hsiteA A_hsiteC A_keepWA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require RelroLawsA.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma below_disjK : forall lo hi A n, A + n <= lo -> disjoint_from [(lo, hi)] A n.
Proof. intros lo hi A n H. cbn [disjoint_from]. split; [lia| exact I]. Qed.

 
Lemma stk_sh_belowK : forall spT lo', spT <= 2 ^ 47 -> 131072 <= spT -> 0x7fff7f800000 <= lo' ->
  shadow_of (spT - 131072) + Z.of_nat (nshz (spT - 131072) 131072) <= lo'.
Proof.
  intros spT lo' H1 H2 H3.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_minvA.shadow_of_div,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_minvA.nshz_val by lia.
  unfold SHB. Z.div_mod_to_equations. lia.
Qed.

 
Lemma keep_copy_eqK : forall (bs : list Z), Forall (fun b => 0 <= b < 256) bs ->
  map byte_of (ltakeN DslZlib.KEEP_MAX bs) ++ repeatN 0 0
  = firstn (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.keep_nA (zlength bs))) bs.
Proof.
  intros bs FB. rewrite repeatN_repeat. cbn [N.to_nat repeat]. rewrite app_nil_r.
  rewrite map_byte_of_id by (apply bytes_ok_ltakeN; exact FB).
  rewrite ltakeN_firstn.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.keep_nA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.KEEP_MAXA,
    zlength.
  change (N.to_nat DslZlib.KEEP_MAX) with (Z.to_nat 8192).
  destruct (Z_le_dec (Z.of_nat (length bs)) 8192) as [LE|GT].
  - rewrite Z.min_l by lia. rewrite Nat2Z.id. rewrite !firstn_all2 by lia. reflexivity.
  - rewrite Z.min_r by lia. reflexivity.
Qed.

 
Lemma bytes_at_of_rdnK : forall (M : mem) n a bs,
  rdn psegs M (Mem.wa a) n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> bytes_at psegs M a bs.
Proof.
  intros M n. induction n as [|n IH]; intros a bs H Ha Hn.
  - cbn in H. injection H as <-. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - rewrite Mem.rdn_unfold in H.
    destruct (Mem.mrd psegs M (Mem.wa a)) as [b|] eqn:E; [|discriminate].
    rewrite Mem.wa_succ in H.
    destruct (rdn psegs M (Mem.wa (a + 1)) n) as [r|] eqn:E2; [|discriminate]. injection H as <-.
    pose proof (IH (a + 1) r E2 ltac:(lia) ltac:(lia)) as (_ & L & B).
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. exact E.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn in Hi. lia.
Qed.

 
Lemma mfA_refl : forall (d : DS), d_pc d <= d_fe d -> mfA 0 d d.
Proof.
  intros d H. constructor; try reflexivity; try lia.
  - exists []. reflexivity.
  - exists []. reflexivity.
Qed.



Lemma mfA_keepK : forall (d : DS) p t slot X e, d_pc d <= d_fe d ->
  mfA 0 d (sd_h (sd_blocks (hclr slot (snd (u8DA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA d p t)))) X) e).
Proof.
  intros d p t slot X e H.
  unfold hclr, u8DA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA. cbn.
  destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|GT]; cbn; constructor; cbn; try reflexivity; try lia.
  - exists []. reflexivity.
  - exists [(p, t)]. reflexivity.
  - exists []. reflexivity.
  - exists [(p, t)]. reflexivity.
Qed.

 
Lemma nthN_set_nthN_caseK : forall {A} (l : list A) i (a d0 : A), nthN i (set_nthN i l a) d0 = a \/ nthN i (set_nthN i l a) d0 = d0.
Proof.
  intros A l i a d0. rewrite nthN_nth, set_nthN_set_nth.
  destruct (Nat.lt_ge_cases (N.to_nat i) (length l)) as [L|L].
  - left. apply nth_set_nth_same. exact L.
  - right. apply nth_overflow. rewrite length_set_nth. exact L.
Qed.

Section KsiteA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).
   
  Hypothesis MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis AMC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
    librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds))
    /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs))
    /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
    lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arenaA LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = DslZlib.ZO_raw bs \/ o = DslZlib.ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arenaA LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_FILE : forall m d ps LA LBL i kind o bs pv, librep m d ps LA LBL -> (i < 16)%N ->
    nthN i (d_h d) h_empty = h_empty ->
    (kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs) -> 0 < pv < 2^64 -> bytes_at psegs m pv (to_bytes bs) ->
    (exists p A t, In (p, A, t) (pay_arenaA LA) /\ pv = A + 16 /\ 16 + zlength bs <= t) ->
    (forall j, (j < 16)%N -> j <> i -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> pv) ->
    forall (m0 : mem) (d0 : DS) ps0 LA0 LBL0 blk, librep m0 d0 ps0 LA0 LBL0 -> d_t d0 = d_t d -> LA = blk :: LA0 ->
    (forall a, pv <= a < pv + zlength bs -> ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA0) a) ->
    librep m (sd_h d (set_nthN i (d_h d) (hput_eA kind o (zlength bs)))) (set_nthN i ps pv) LA LBL.
   
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
   
  Hypothesis AM_KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.A_DEFLATE_END (ZKD z ds) pv F i d.
  Hypothesis AM_KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtA librep hp AI glob_shzA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hclearA.A_INFLATE_END (ZKI z st) pv F i d.

  

  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdout__buf + 0x428) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.

   
  Definition keepC_postA (F : actxA) (d : DS) (m : mem) (c : vmc) (LA : list ablk3) (sp : Z) (frame : list cell)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : unit * DS -> PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc'
        /\ (exists (LA' LBL' : list ablk3) (errv' : word),
              MemInvAo librep hp AI glob_shzA F RNG' (snd r) s' m' c' LA' LBL' errv'
              /\ (LA' = LA \/ exists blk, LA' = blk :: LA))
        /\ rw_cells psegs m' sp frame
        /\ presFA AI F (winVA F) m m' /\ dinv (snd r) /\ mfA 0 d (snd r)
        /\ (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
              wview psegs m' (wa a) <> None)
         
        /\ d_t (snd r) = d_t d
         
        /\ (forall j, (j < 16)%N ->
              (nthN j (d_h (snd r)) h_empty = nthN j (d_h d) h_empty /\ nthN j (pws c') 0 = nthN j (pws c) 0)
              \/ (lib_payload (h_p (nthN j (d_h (snd r)) h_empty)) = false
                  /\ forall b, In b LA -> ~ (ab3_addr b <= nthN j (pws c') 0 < ab3_addr b + ab3_size b))).

   
  Definition keep_siteC_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (kind : Z) (bs : list Z) (psrc : Z) (bsrc : ablk3)
           (sp : Z) (frame : list cell)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      0 < zlength (d_prog d) -> d_pc d <= d_fe d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      ac_sp F - ARM_STACK_A + KILL_STACK_A + 64 + 48 <= sp ->
      (kind = K_RAW \/ kind = K_ZBUF) -> Forall (fun b => 0 <= b < 256) bs -> zlength bs < 2^63 ->
      bytes_at psegs m psrc (to_bytes bs) -> In bsrc (ac_lb F ++ LA ++ LBL) ->
      ab3_addr bsrc + 16 <= psrc -> psrc + zlength bs <= ab3_addr bsrc + ab3_size bsrc ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (@keepD PStateA aptrA (amallocD RESV) afreeD kind bs d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ keepC_postA F d m c LA sp frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz psrc) (wz (zlength bs))
                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_KEEP) fc None m (seg_rom psegs)).

   
  Lemma zraw_ciK : forall F LB sp m m' a, actx_siteA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI LB sp (V_A F) m m' ->
    (exists iv, In iv CI /\ fst iv <= a < snd iv) ->
    m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).
  Proof.
    intros F LB sp m m' a AOK ZP (iv & IN & Hr).
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
    apply ZP; [lia| right; left; exists iv; split; [exact IN| lia]|]. lia.
  Qed.

   
  Lemma zraw_ci_shK : forall F LB sp m m' a', actx_siteA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI LB sp (V_A F) m m' ->
    (exists iv, In iv CI /\ fst iv <= a' < snd iv) ->
    m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
    /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None).
  Proof.
    intros F LB sp m m' a' AOK ZP Ha'.
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VR & VIM & _).
    pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
    assert (A47 : 0 <= a' < 2 ^ 47).
    { destruct Ha' as (iv & Hin & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hin) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI. lia. }
    apply ZP.
    - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - right; right; right. exists a'. split; [right; left; exact Ha'|].
      symmetry. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_sitesA.shad_shadow_of.
    - unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, A_V_SIZE, VSIZE in *. rewrite Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma artcells_ashenvK : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.artcells m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv m.
  Proof.
    intros m H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.artcells in H.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv.
    repeat match type of H with _ /\ _ => let H1 := fresh "C" in destruct H as [H1 H] end.
    repeat (match goal with |- _ /\ _ => split end); assumption.
  Qed.

   
  Lemma spine_strs_rsegK : Forall (fun p : Z * list Z => AddrA.img_lo <= fst p /\ fst p + zlength (snd p) + 64 <= (AddrA.seg1_lo + 0x1000))
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.PenvA.A_SPINE_STRS.
  Proof.
    assert (B : forallb (fun p : Z * list Z => (AddrA.img_lo <=? fst p) && (fst p + zlength (snd p) + 64 <=? (AddrA.seg1_lo + 0x1000)))
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.PenvA.A_SPINE_STRS = true) by (vm_compute; reflexivity).
    apply Forall_forall. intros p Hp. pose proof (proj1 (forallb_forall _ _) B p Hp) as X.
    apply andb_prop in X. destruct X as [X1 X2]. apply Z.leb_le in X1, X2. lia.
  Qed.

  

  Lemma penvA_m_zkeepA : forall F LB sp m m' L RNG st LB0 L' RNG' st' LB',
    actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI LB sp (V_A F) m m' ->
    AHEAPa L RNG st LB0 m -> AHEAPa L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.PenvA.penvA_m m'.
  Proof.
    intros F LB sp m m' L RNG st LB0 L' RNG' st' LB' AOK ZP HP HP'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.PenvA.penvA_m.
    intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP') as RTC'.
     
    assert (KSH : forall lo hi s0, (exists iv, In iv CI /\ fst iv <= 8 * (lo / 8) /\ hi <= snd iv) -> 0 <= lo -> lo < hi ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad lo <= s0
                <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (hi - 1) ->
              m' (Mem.wa s0) = m (Mem.wa s0) /\ (wview psegs m (Mem.wa s0) <> None -> wview psegs m' (Mem.wa s0) <> None)).
    { intros lo hi s0 (iv & IN & I1 & I2) L0 LH Hs.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Hs.
      rewrite !Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs.
      assert (E : shadow_of (8 * (s0 - 2147450880)) = s0).
      { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (s0 - 2147450880)) with ((s0 - 2147450880) * 8) by ring. rewrite Z.div_mul by lia. lia. }
      rewrite <- E. apply (zraw_ci_shK F LB sp m m' _ AOK ZP). exists iv. split; [exact IN|].
      Z.div_mod_to_equations. lia. }
    split; [exact (artcells_ashenvK _ RTC')|].
    split.
    { exists can. split.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact S1|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp in Ha.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP' a),
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP a)
          by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI; lia).
        reflexivity.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact S2|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard in Ha.
        destruct ACI_SSP as (iv & IN & I1 & I2).
        apply (proj1 (zraw_ciK F LB sp m m' a AOK ZP ltac:(exists iv; split; [exact IN| lia]))). }
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout in *.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.Stdio_kit.r_lo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.Stdio_kit.r_hi
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi] in *.
      split; [| exact LT]. destruct SH as (U & H64 & WR & AB).
      split; [| split; [exact H64| split; [| exact AB]]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
        apply (proj1 (KSH (AddrA.d_stdout__buf + 8) (AddrA.d_stdout__buf + 0x408) s0
                        ltac:(destruct ACI_BUFH as (iv & IN & I1 & I2); exists iv; split; [exact IN| cbn; lia])
                        ltac:(lia) ltac:(lia) Hs)).
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_sitesA.wr_at_keepA; [exact WR|]. intros x Hx. cbn in Hx.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Hx.
        rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
        assert (Hx' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad AddrA.d_ofl_lock <= x
                      <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad ((AddrA.d_stdout__buf + 0x428) - 1)).
        { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        destruct (KSH AddrA.d_ofl_lock (AddrA.d_stdout__buf + 0x428) x
                    ltac:(destruct ACI_BUFH as (iv & IN & I1 & I2); exists iv; split; [exact IN| cbn; lia])
                    ltac:(lia) ltac:(lia) Hx') as [E W].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    pose proof spine_strs_rsegK as SB.
    apply Forall_forall. intros [a str] Hp.
    pose proof (proj1 (Forall_forall _ _) STRS _ Hp) as (B & FB & A1 & A2 & U & AW).
    pose proof (proj1 (Forall_forall _ _) SB _ Hp) as (R1 & R2). cbn [fst snd] in *.
    destruct ACI_RSEG as (iv & IN & I1 & I2).
    assert (CI1 : forall x, AddrA.img_lo <= x < (AddrA.seg1_lo + 0x1000) -> exists iv, In iv CI /\ fst iv <= x < snd iv)
      by (intros x Hx; exists iv; split; [exact IN| lia]).
    split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B|]. intros i Hi.
      rewrite length_app in Hi. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb in Hi.
      rewrite length_map in Hi. cbn [length] in Hi. unfold zlength in R2.
      destruct (zraw_ciK F LB sp m m' (a + Z.of_nat i) AOK ZP ltac:(apply CI1; lia)) as [E _].
      unfold mrd. rewrite E. reflexivity.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
      apply (proj1 (KSH a (a + zlength str + 1) s0
                      ltac:(exists iv; split; [exact IN| unfold zlength in *; Z.div_mod_to_equations; lia])
                      ltac:(lia) ltac:(unfold zlength in *; lia) Hs)).
    - destruct AW as (AR & AN & RLO & RHI & W1 & W2 & W3 & W4 & SW). split; [exact AR|]. split; [exact AN|].
      exists (64 * (a / 64)), (64 * ((a + (zlength str + 1) + 63) / 64)).
      assert (Wb : RLO <= 64 * (a / 64) /\ 64 * ((a + (zlength str + 1) + 63) / 64) <= RHI) by (Z.div_mod_to_equations; lia).
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
       
      unfold shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *. destruct SW as (Sw0 & Sw1 & Sw2).
      unfold zlength in *.
      assert (WIN : shadow_of RLO <= shadow_of (64 * (a / 64))
                    /\ shadow_of (64 * (a / 64))
                       + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                       <= shadow_of RLO + Z.of_nat (nshz RLO (RHI - RLO))
                    /\ AddrA.img_lo <= 8 * (shadow_of (64 * (a / 64)) - 2147450880)
                    /\ 8 * (shadow_of (64 * (a / 64))
                            + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                            - 2147450880) <= (AddrA.seg1_lo + 0x1000)).
      { unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      destruct WIN as (WN1 & WN2 & WN3 & WN4).
      split; [lia|]. split; [lia|]. intros i Hi.
      assert (E : shadow_of (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) = shadow_of (64 * (a / 64)) + i).
      { unfold shadow_of at 1. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) with ((shadow_of (64 * (a / 64)) + i - 2147450880) * 8) by ring.
        rewrite Z.div_mul by lia. lia. }
      destruct (zraw_ci_shK F LB sp m m' (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) AOK ZP ltac:(apply CI1; lia))
        as [_ W1'].
      rewrite E in W1'. apply W1'.
      replace (shadow_of (64 * (a / 64)) + i) with (shadow_of RLO + (shadow_of (64 * (a / 64)) + i - shadow_of RLO)) by ring.
      apply Sw2. lia.
  Qed.

  

  Lemma minvo_frameK : forall F RNG (d : DS) s m m' W S (c : vmc) LA LBL errv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d LA -> VAT psegs m' (V_A F) c ->
    MemInvAo librep hp AI glob_shzA F RNG d s m' c LA LBL errv.
  Proof.
    intros F RNG d s m m' W S c LA LBL errv MO AOK MU WM WA SI MI' ST' SO' SZ' SCR' V'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact V'|]. split; [exact REL|]. split; [exact WF|].
    split. { eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { eapply librep_frame_armA; try eassumption. eapply arena_chain_blocks_ofA. exact CH. }
    split; [eapply aef_cells_frame_armA; eassumption|].
    split; [exact SO'|].
    split. { eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply errno_frame_armA; eassumption|].
    split; [eapply astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply rauxv_ok_frame_armA; eassumption|].
    split; [eapply rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply shz0_V_frame_armA; eassumption|].
    split; [eapply glob_shz_frame_armA; eassumption|].
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  

  Lemma blk_factsK : forall L RNG st LB m p A k P n,
    AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A k) LB ->
    A <= P -> P + n <= A + k -> 0 < n ->
    shz psegs m P n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.asan_win m P n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n.
  Proof.
    intros L RNG st LB m p A k P n HA IN H1 H2 H3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (KQ & (BK & B0 & BT & BM) & BRNG & _ & ABS & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AREQMAX in KQ.
    split; [| split; [| split]].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.ShzHeapA.shz_of_ablock_any;
        [exact ABS| lia| lia| Z.div_mod_to_equations; lia| lia| lia| lia].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|].
      split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|]. unfold shw. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
      replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
        by (unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia).
      replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO));
        [exact WRW|].
      unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact BRNG| lia| lia].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.win_shad_rng_blk; [exact HA| exact IN| lia| lia| lia].
  Qed.

   
  Lemma fpA_monoK : forall F RNG RNG', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' -> fpA F RNG -> fpA F RNG'.
  Proof.
    intros F RNG RNG' LE (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    assert (R : forall a n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG a n ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG' a n)
      by (intros a n H; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE H)).
    exact (conj (R _ _ F1) (conj (R _ _ F2) (conj (R _ _ F3) (conj (R _ _ F4)
             (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng_mono _ _ _ LE F5)
             (conj (R _ _ F6) (conj (R _ _ F7) (conj (R _ _ F8) (R _ _ F9))))))))).
  Qed.

   
  Lemma blk_belowK : forall F RNG m s LA LBL b,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= ATOP.
  Proof.
    intros F RNG m s LA LBL b HP Hb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb) as (R1 & R2 & R3).
    pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
    lia.
  Qed.

  Theorem keep_siteC : keep_siteC_stmt.
  Proof.
    unfold keep_siteC_stmt.
    intros F RNG d s m c LA LBL errv kind bs psrc bsrc sp frame
           x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI PLP PCFE RSV FRM FSZ SPT SP16 SPLO KO FB BL63 PBS INS BS1 BS2 RA2 FRM0.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, KILL_STACK_A in *.
    pose proof (bytes_at_bound _ _ _ _ PBS) as PBB. unfold to_bytes in PBB. rewrite length_map in PBB.
    assert (ZL : 0 <= zlength bs) by (unfold zlength; lia).
    assert (KZ : 0 <= kind < 2 ^ 64) by (destruct KO as [-> | ->]; unfold K_RAW, K_ZBUF; lia).
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
     
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
     
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (FSTKk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.keep_enterA RNG x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc sp (V_A F) kind psrc (zlength bs)
              (ac_lo F)); try (unfold zu64; lia); try lia; try exact FSTKk; [exact STL| exact MI| |].
    -  
      intros N0 m1 MU1 WM1 MI1 ST1.
      assert (Ebs : bs = []) by (destruct bs; [reflexivity| exfalso; unfold zlength in N0; cbn in N0; lia]). subst bs.
      unfold keepD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl|].    
      assert (FRM1 : rw_cells psegs m1 sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU1| exact WM1| cbn; lia]).
      assert (STF1 : stk psegs m1 (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m1 (ac_lo F) sp frame ST1 FRM1 ltac:(lia)) as X. rewrite FSZ in X. exact X. }
      assert (WA1 : warmA F [(sp - 48, sp)] []) by (apply warmA_cons_stk; [lia| lia| apply warmA_nil]).
      assert (SI1 : scr_ivsA LA []) by (intros iv []).
      eexists x1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m1, c.
      split; [reflexivity|]. split; [exact FRM0|].
      split.
      { exists LA, LBL, errv. split; [| left; reflexivity].
        eapply minvo_frameK; [exact MO0| exact AOK| exact MU1| exact WM1| exact WA1| exact SI1| exact MI1| exact STF1| | | |].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA;
            [exact SO| exact MU1| exact WM1| apply below_disjK; lia| apply below_disjK; lia].
        - unfold stk_shz0, shz0, ARM_STACK_A in *. eapply u8ro_transport; [exact SZ0| exact MU1|]. rewrite repeat_length.
          apply below_disjK. pose proof (stk_sh_belowK (ac_sp F) (ac_lo F) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
        - cbn [snd]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
            [exact SCR| reflexivity| exact MU1| exact WM1| apply below_disjK; lia| apply below_disjK; lia
            | apply below_disjK; lia| apply below_disjK; lia|].
          intros b Hb. apply below_disjK.
          assert (BB : ab3_addr b + ab3_size b <= ATOP).
          { apply (blk_belowK F RNG m s LA LBL b HP). apply in_or_app. right. apply in_or_app. left. exact Hb. }
          lia.
        - unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size.
          apply below_disjK. lia. }
      split; [exact FRM1|].
      split; [eapply presF_armA; eassumption|].
      cbn [snd]. split; [exact DI|]. split; [apply mfA_refl; exact PCFE|].
      split; [intros a _ _ W; apply WM1; exact W|]. split; [reflexivity|]. intros j _. left. split; reflexivity.
    -  
      intros Nn m1 MU1 WM1 MI1 ST1 KF1.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.keep_nA_range (zlength bs) ltac:(lia)) as NR.
      destruct bs as [|b0 bs0]; [exfalso; apply Nn; reflexivity|]. cbn [keepD]. set (bs := b0 :: bs0) in *. clearbody bs.
      set (n' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.keep_nA (zlength bs)) in *.
       
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps. unfold DslPrimD.dsl_dup.
      change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. cbv zeta.
      assert (LENF : lengthN (ltakeN DslZlib.KEEP_MAX bs) = Z.to_N n').
      { rewrite lengthN_length, ltakeN_firstn, length_firstn. subst n'.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.keep_nA,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.KEEP_MAXA, zlength.
        change (N.to_nat DslZlib.KEEP_MAX) with (Z.to_nat 8192). lia. }
      rewrite LENF, N.add_0_r. change (65536 <? 0)%N with false. rewrite orb_false_r, orb_diag.
      replace (65536 <? Z.to_N n')%N with false by (symmetry; apply N.ltb_ge; lia).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
       
      assert (FRM1 : rw_cells psegs m1 sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU1| exact WM1| cbn; lia]).
      assert (KF1' : rw_cells psegs m1 (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) by exact KF1.
      assert (STF1 : stk psegs m1 (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m1 (ac_lo F) (sp + -48) _ ST1 KF1' ltac:(lia)) as X.
        cbn [cells_size csize Nat.add] in X. replace (sp + -48 + Z.of_nat 48) with sp in X by lia.
        pose proof (stk_release psegs m1 (ac_lo F) sp frame X FRM1 ltac:(lia)) as Y. rewrite FSZ in Y. exact Y. }
      assert (WA1 : warmA F [(sp - 48, sp)] []) by (apply warmA_cons_stk; [lia| lia| apply warmA_nil]).
      assert (SI1 : scr_ivsA LA []) by (intros iv []).
      assert (MO1 : MemInvAo librep hp AI glob_shzA F RNG d s m1 c LA LBL errv).
      { eapply minvo_frameK; [exact MO0| exact AOK| exact MU1| exact WM1| exact WA1| exact SI1| exact MI1| exact STF1| | | |].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA;
            [exact SO| exact MU1| exact WM1| apply below_disjK; lia| apply below_disjK; lia].
        - unfold stk_shz0, shz0, ARM_STACK_A in *. eapply u8ro_transport; [exact SZ0| exact MU1|]. rewrite repeat_length.
          apply below_disjK. pose proof (stk_sh_belowK (ac_sp F) (ac_lo F) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
            [exact SCR| reflexivity| exact MU1| exact WM1| apply below_disjK; lia| apply below_disjK; lia
            | apply below_disjK; lia| apply below_disjK; lia|].
          intros b Hb. apply below_disjK.
          assert (BB : ab3_addr b + ab3_size b <= ATOP).
          { apply (blk_belowK F RNG m s LA LBL b HP). apply in_or_app. right. apply in_or_app. left. exact Hb. }
          lia.
        - unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size.
          apply below_disjK. lia. }
      pose proof MO1 as (V1 & _ & _ & _ & _ & HP1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & _ & SZ1 & _ & _ & _ & _ & (PEN1m & PEN1r)).
       
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_sitesA.zalloc_siteA RESV librep hp AI glob_shzA);
          try eassumption;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in *;
          try lia; try (Z.div_mod_to_equations; lia).
        unfold stk_shz0, ARM_STACK_A in SZ1 |- *.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_sp F - 131072) 131072);
          [lia| lia| lia| lia| lia| exact SZ1]. }
      cbv beta. intros [ok d1] s1 RNG1 ms1 [FPLE1 PO].
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & ZC & VH2 & CASE).
      pose proof ZC as (MI2 & ST2 & ERR2 & AUX2 & SOE2 & AEF2 & SO2 & PAY2 & CFG2 & UP2 & RT2 & SZ2 & SW2 & SZV2 & GS2
                        & FRK2 & PR12 & ZP2).
      rewrite (ret_pc_even (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.A_KEEP_RET1))
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.A_KEEP_RET1; cbn; lia).
      assert (FRM2 : rw_cells psegs m2 sp frame) by (apply (FRK2 _ _ FRM1); lia).
      assert (KF2 : rw_cells psegs m2 (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
        by (apply (FRK2 _ _ KF1'); cbn [cells_size csize Nat.add]; lia).
      destruct (stk_split psegs m2 (ac_lo F) (sp + -48) (ac_sp F) ST2 ltac:(lia)) as [ST2lo _].
      assert (FSTK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG1 (ac_lo F) (sp - ac_lo F))
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; [exact FPLE1| exact FSTKk]).
       
      assert (PRF2 : presFA AI F (winVA F) m m2).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [| exact PR12].
        eapply presF_armA; eassumption. }
      assert (WR2 : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                      wview psegs m2 (wa a) <> None).
      { intros a Ha (b & Hb & Hr) W. apply WM1 in W.
        apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s LA LBL (sp + -48) m1 m2
                        AOK HP1 ZP2 b a ltac:(rewrite app_assoc; apply in_or_app; left; exact Hb) Hr)).
        exact W. }
      destruct ok; cbn [fst snd].
      +  
        destruct CASE as (p & A & -> & -> & BR & LOK & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & BP2 & RA1 & RSA1).
        pose proof BR as (BA1 & BA2 & BA3 & BA4).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BA1.
        assert (NE' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.keep_nA (zlength bs) = n') by reflexivity.
        assert (NLE : n' <= zlength bs)
          by (subst n'; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.keep_nA,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.KEEP_MAXA; lia).
        pose proof (keep_copy_eqK bs FB) as ECOPY. rewrite NE' in ECOPY.
        set (COPY := firstn (Z.to_nat n') bs) in *. rewrite ECOPY.
        assert (LCOPY : length COPY = Z.to_nat n') by (subst COPY; rewrite length_firstn; unfold zlength in *; lia).
        assert (ZLC : zlength COPY = n') by (unfold zlength; rewrite LCOPY; lia).
        assert (FBC : Forall (fun b => 0 <= b < 256) COPY) by (subst COPY; apply bytes_ok_firstn; exact FB).
         
        assert (HP2h : AHEAPa (ac_L F) RNG1 (psa_m s1)
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + n') :: LBa F LA LBL) m2).
        { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HP2].
          unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc.
          apply Permutation_sym. apply Permutation_middle. }
         
        pose proof (blk_belowK F RNG m s LA LBL bsrc HP INS) as SRCB.
        assert (INSg : In bsrc (ac_lb F ++ ((p, A, 16 + n') :: LA) ++ LBL)).
        { apply in_app_or in INS. destruct INS as [H|H]; apply in_or_app; [left; exact H| right; right; exact H]. }
        assert (PBS1 : bytes_at psegs m1 psrc (to_bytes bs)).
        { eapply bytes_at_transport; [exact PBS| exact MU1|]. unfold to_bytes. rewrite length_map.
          apply below_disjK. unfold zlength in *. lia. }
        assert (PBS2 : bytes_at psegs m2 psrc (to_bytes bs)).
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact PBS1|]. intros i Hi.
          unfold to_bytes in Hi. rewrite length_map in Hi.
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s LA LBL (sp + -48) m1 m2
                      AOK HP1 ZP2 bsrc (psrc + Z.of_nat i) INS ltac:(unfold zlength in *; lia)) as [E _].
          unfold Mem.mrd. rewrite E. reflexivity. }
        assert (RD2 : rdn psegs m2 (wz psrc) (Z.to_nat n') = Some (to_bytes COPY)).
        { pose proof (Mem.bytes_at_rdn psegs m2 psrc (to_bytes bs) 0 (Z.to_nat n') PBS2
                        ltac:(unfold to_bytes, zlength in *; rewrite length_map; lia)) as X.
          replace (psrc + Z.of_nat 0) with psrc in X by lia. cbn [skipn] in X.
          unfold to_bytes in X |- *. subst COPY. rewrite firstn_map in X. exact X. }
         
        destruct bsrc as [[ps As] ks]. unfold ab3_addr, ab3_size in BS1, BS2, SRCB. cbn [fst snd] in BS1, BS2, SRCB.
        assert (INSb : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap ps) As ks)
                          (LBa F ((p, A, 16 + n') :: LA) LBL))
          by (apply in_or_app; left; apply (in_map to_ablock) in INSg; exact INSg).
        destruct (blk_factsK _ _ _ _ _ ps As ks psrc n' HP2 INSb ltac:(lia) ltac:(lia) ltac:(lia))
          as (SHP & AWP & RP & WSP).
        destruct (blk_factsK _ _ _ _ _ p A (16 + n') (A + 16) n' HP2h (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia))
          as (SHQ & AWQ & RQ & WSQ).
         
        assert (APART : A + (16 + n') <= As \/ As + ks <= A).
        { assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + n')
                       <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap ps) As ks).
          { intros E. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2h) as ND.
            inversion ND as [|x l NI ND']; subst. apply NI. rewrite E.
            apply in_or_app; left. apply (in_map to_ablock) in INS. exact INS. }
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2h
                        (or_introl eq_refl) (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ INS)))) NE) as D.
          cbn in D. exact D. }
        assert (MAPQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m2 (A + 16) n').
        { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.cells_mapped m2 (A + 16) _ BP2
                        ltac:(lia)) as X.
          cbn [cells_size csize] in X. rewrite Nat.add_0_r, Z2Nat.id in X by lia. exact X. }
        assert (SZW2 : stk_shz0 psegs m2 (sp + -48) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.AM_STK).
        { unfold stk_shz0, ARM_STACK_A in SZ2 |- *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
          apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (ac_sp F - 131072) 131072);
            [lia| lia| lia| lia| lia| exact SZ2]. }
        assert (FIMG1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG1 AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)).
        { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le _ _ _ _ FPLE1 FIMG) as X.
          exact X. }
         
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.keep_copyA RNG1 x1 (wz (ac_gp F)) (wz RATP_A)
                  x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) kind psrc (zlength bs) (ac_lo F)
                  ltac:(unfold zu64; lia) ltac:(unfold zu64, zlength in *; lia) ltac:(lia) ltac:(lia) FSTK1
                  _ m2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (A + 16) (to_bytes COPY) AMC Nn);
          rewrite ?NE'.
        all: try exact ST2lo. all: try exact KF2. all: try exact MI2. all: try exact RD2. all: try exact MAPQ.
        all: try exact SHP. all: try exact SHQ. all: try exact AWP. all: try exact AWQ. all: try exact RT2.
        all: try exact SZW2. all: try exact FIMG1. all: try exact RP. all: try exact RQ. all: try exact WSP.
        all: try exact WSQ.
        1-9: clear - BA1 BA3 AH BS1 BS2 NLE SRCB APART SPLO ALS ALO AL SPT AAB AB47; unfold HIGHMEM_LO; lia.
        intros m3 u0 u1 u2 b4 b5 b6 b7 u3 u4 u5 u6 AG3 SZ3 GR3 MI3 ST3.
        

        assert (WB3 : forall x : word, ~ (A + 16 <= bv_unsigned x < A + 16 + n') ->
                  ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                      (stk_out (sp + -48) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.AM_STK) (bv_unsigned x) ->
                  m3 x = m2 x).
        { intros x H1 H2. rewrite (AG3 x H2).
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.wbytes_inside;
            [lia| unfold to_bytes; rewrite length_map, LCOPY, Z2Nat.id by lia; lia
            | unfold to_bytes; rewrite length_map, LCOPY, Z2Nat.id by lia; exact H1]. }
        assert (OUTS : forall a, ~ (sp - 4144 <= a < sp - 48) ->
                  ~ (shadow_of (sp - 4144) <= a < shadow_of (sp - 4144) + Z.of_nat (nshz (sp - 4144) 4096)) ->
                  ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                      (stk_out (sp + -48) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.AM_STK) a).
        { intros a H1 H2. unfold stk_out, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
          replace (sp + -48 - 4096) with (sp - 4144) by lia. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
          intros [HH|[HH|[]]]; lia. }
        pose proof SZW2 as SZW2u. pose proof SZ3 as SZ3u.
        unfold stk_shz0, shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in SZW2u, SZ3u.
        replace (sp + -48 - 4096) with (sp - 4144) in SZW2u, SZ3u by lia.
        assert (SHL : AddrA.img_hi <= shadow_of (sp - 4144)).
        { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        assert (E23 : forall a, 0 <= a < 2^64 -> ~ (A + 16 <= a < A + 16 + n') -> ~ (sp - 4144 <= a < sp - 48) ->
                  m3 (wa a) = m2 (wa a)).
        { intros a Ha NQ NS.
          destruct (Z_lt_le_dec a (shadow_of (sp - 4144))) as [L1|L1];
            [| destruct (Z_lt_le_dec a (shadow_of (sp - 4144) + Z.of_nat (nshz (sp - 4144) 4096))) as [L2|L2]].
          - apply WB3; rewrite wa_unsigned by lia; [exact NQ| apply OUTS; lia].
          - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.zero_window_eq; [exact SZW2u| exact SZ3u| lia| exact SHL| lia].
          - apply WB3; rewrite wa_unsigned by lia; [exact NQ| apply OUTS; lia]. }
         
        assert (FRA : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= A \/ A + (16 + n') <= ab3_addr b).
        { intros b Hb.
          assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + n') <> to_ablock b).
          { intros E. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2h) as ND.
            inversion ND as [|x l NI ND']; subst. apply NI. rewrite E. apply in_or_app; left. apply in_map. exact Hb. }
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2h
                        (or_introl eq_refl) (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Hb)))) NE) as D.
          destruct b as [[pb Ab] kb]. unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
         
        assert (ZP23 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI (LBa F LA LBL) (sp + -48) (V_A F) m2 m3).
        { intros a Ha HC NV. split; [| intros W; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR3); exact W].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.client_lo AI _ _ _ _ _ (sp + -48) a HP1 HC) as CL.
          apply E23; [exact Ha| |lia].
          intros HB'. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.blk_not_client AI _ _ _ _ _ p A (16 + n')
                                (sp + -48) a HP2h); [lia| lia| exact HC]. }
        assert (ZP13 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI (LBa F LA LBL) (sp + -48) (V_A F) m1 m3).
        { intros a Ha HC NV. destruct (ZP2 a Ha HC NV) as [E1 W1]. destruct (ZP23 a Ha HC NV) as [E2 W2].
          split; [congruence| auto]. }
         
        set (W3 := [(A + 16, A + 16 + n'); (sp - 4144, sp - 48);
                    (shadow_of (sp - 4144), shadow_of (sp - 4144) + Z.of_nat (nshz (sp - 4144) 4096))]).
        assert (MU23 : munch W3 m2 m3).
        { intros x Hx. unfold W3 in Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
          apply WB3; [exact H1| apply OUTS; assumption]. }
        assert (HP3 : AHEAPa (ac_L F) RNG1 (psa_m s1)
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + n') :: LBa F LA LBL) m3).
        { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 W3 HP2h MU23
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR3) _).
          unfold W3. constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd];
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
          - right; left. eexists. split; [left; reflexivity| cbn; lia].
          - left; left. lia.
          - right; right; left.
            unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
              rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
              rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
         
        assert (SZV3 : shz0 psegs m3 (V_A F) VSIZE).
        { pose proof SZV2 as X. unfold A_V_SIZE in X. unfold shz0, u8ro in X |- *.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact X|]. intros i Hi.
          rewrite repeat_length in Hi. pose proof (nshz_val (V_A F) VSIZE ltac:(unfold V_A, A_V_OFF in *; lia) ltac:(unfold VSIZE; lia)) as NV.
          unfold Mem.mrd. rewrite E23; [reflexivity| | |];
            clear - Hi NV VIM VT BA1 BA3 NR AL AH ALO ALS SPLO; unfold shadow_of, SHB in *; rewrite Z.shiftr_div_pow2 in * by (unfold V_A, A_V_OFF in *; lia);
            change (2 ^ 3) with 8 in *; unfold VSIZE in *; Z.div_mod_to_equations; lia. }
        assert (ST3s : stk psegs m3 (ac_lo F) (sp + -48)) by (exact (proj1 (stk_split psegs m3 (ac_lo F) (sp + -48) sp ST3 ltac:(lia)))).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP2 HP3 RT2) as RT3.
         
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_sitesA.zkeep_minvA librep hp AI glob_shzA LR_FRAME GS_FRAME
                    ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                    F RNG RNG1 d s s1 m1 m3 c LA LBL errv (sp + -48) _ AOK MO1 ltac:(lia) ltac:(lia) FPLE1 MI3 ST3s SOE2 RT3
                    SZV3 ZP13 HP3 (fun x Hx => or_intror Hx))
          as (COM3 & VH3 & CH3o & SCR3o & LR3o).
        pose proof COM3 as (MI3' & STK3 & ERR3 & AUX3 & SOE3 & AEF3 & SO3 & PAY3 & CFG3 & UP3 & RT3' & SZ03 & SW3 & SZV3'
                            & GS3 & FRK3 & PR13 & ZP13').
         
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_sitesA.zgrantA_fields d p (16 + n'))
          as (EA & EH & ET & EB & EP & EC & EL).
        set (d1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA d p (16 + n')) in *.
        set (c2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_sitesA.zgrowA_c c A (16 + n')) in *.
        assert (EAR2 : mv_arena c2 = A) by reflexivity.
        assert (PWS2 : pws c2 = pws c) by reflexivity.
        assert (VLO : AddrA.img_hi <= ac_fr F /\ V_A F + A_V_SIZE <= A \/ AddrA.img_hi <= ac_fr F /\ A + (16 + n') <= V_A F).
        { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2h
                        (or_introl eq_refl) (or_intror (In_LBa_fk _ _ _ _ INF)) ltac:(discriminate)) as D.
          cbn in D. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
        assert (V3 : VAT psegs m3 (V_A F) c2).
        { unfold VAT in V2 |- *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact V2|].
          intros a Ha. rewrite vcells_size in Ha. apply E23; unfold VSIZE, A_V_SIZE, V_A, A_V_OFF in *; lia. }
        assert (CH3 : arena_chain psegs m3 (mv_arena c2) (d_arena d1) ((p, A, 16 + n') :: LA)).
        { rewrite EAR2. rewrite EA in CH2 |- *. cbn [arena_chain] in CH2 |- *.
          destruct CH2 as (E1 & E2 & E3 & AP & TR & next & RC & CHt).
          repeat (split; [first [reflexivity| assumption]|]). exists next. split.
          - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact RC|]. intros a Ha.
            cbn [cells_size csize Nat.add] in Ha. apply E23; clear - Ha AP BA3 NR AH ALO ALS SPLO; lia.
          - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_sitesA.arena_chain_keepA; [| exact CHt].
            intros b A0 cs Hb B1 B2 RCb. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.rw_cells_agreeK; [exact RCb|].
            intros a Ha. assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
            pose proof (FRA b Hb') as Fb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb') as (R1 & R2 & R3).
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
            apply E23; clear - Ha B1 B2 Fb R1 R3 ALO ALS SPLO AH; lia. }
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_sitesA.scratch_okA_grow m3 d d1 LA (p, A, 16 + n') SCR3o ET)
          as SCR3.
        assert (HP3g : AHEAPa (ac_L F) RNG1 (psa_m s1) (LBa F ((p, A, 16 + n') :: LA) LBL) m3).
        { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HP3].
          unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc. apply Permutation_middle. }
        assert (LR3 : librep m3 d1 (pws c2) ((p, A, 16 + n') :: LA) LBL).
        { rewrite PWS2. exact (LR_ARENA m3 d1 (pws c) LA LBL d p A (16 + n') EA EH ET EB LR3o). }
        assert (MO3 : MemInvAo librep hp AI glob_shzA F RNG1 d1 s1 m3 c2 ((p, A, 16 + n') :: LA) LBL errv).
        { refine (conj V3 (conj REL2 (conj WF2 (conj CH3 (conj SCR3 (conj HP3g (conj LR3 (conj _ (conj SO3
                   (conj _ (conj _ (conj IB1 (conj _ (conj _ (conj ERR3 (conj UP3 (conj MI3 (conj STK3
                   (conj AUX3 (conj RT3' (conj SZ03 (conj SW3 (conj SZV3' (conj GS3 (conj VH3 _))))))))))))))))))))))))).
          - exact AEF3.
          - rewrite EP. exact PAY3.
          - rewrite EC. exact CFG3.
          - rewrite EC. exact IB2.
          - rewrite EP. exact IB3.
          - split.
            + eapply penvA_m_zkeepA; [exact AOK| exact ZP13| exact HP1| exact HP3| exact PEN1m].
            + eapply penvA_rng_mono; [exact FPLE1| exact PEN1r]. }
         
        assert (FP1 : fpA F RNG1) by (exact (fpA_monoK F RNG RNG1 FPLE1 FP)).
        assert (DI1 : dinv d1) by (exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_sitesA.zgrantA_dinv d p (16 + n') DI ltac:(lia) LOK)).
        assert (FRM3 : rw_cells psegs m3 sp frame) by (apply (FRK3 _ _ FRM1); lia).
        assert (BQ3 : bytes_at psegs m3 (mv_arena c2 + 16) (to_bytes COPY)).
        { rewrite EAR2.
          assert (LTB : length (to_bytes COPY) = Z.to_nat n') by (unfold to_bytes; rewrite length_map; exact LCOPY).
          assert (BW : bytes_at psegs (CatExec.wbytes m2 (wz (A + 16)) (to_bytes COPY)) (A + 16) (to_bytes COPY)).
          { apply (bytes_at_of_rdnK _ (length (to_bytes COPY))); [| lia| rewrite LTB, Z2Nat.id by lia; lia].
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.SeqExec.rdn_wbytes_hit.
            change (wz (A + 16)) with (Mem.wa (A + 16)). rewrite Mem.wa_unsigned by lia. rewrite LTB, Z2Nat.id by lia. lia. }
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_agree; [exact BW| exact AG3|].
          intros i Hi. rewrite LTB in Hi. apply OUTS; [lia|].
          unfold shadow_of, SHB, nshz, HIGHMEM_LO in *. rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia;
            change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        assert (LPW : forall (j : N) (ob : zobj), (j < 16)%N -> h_p (nthN j (d_h d1) h_empty) = Some ob ->
                  lib_payload (Some ob) = true -> ~ (mv_arena c2 <= nthN j (pws c2) 0 < mv_arena c2 + (16 + n'))).
        { intros j ob Hj Hp Hl. rewrite EAR2, PWS2. rewrite EH in Hp.
          destruct (LR_ZSTRM m d (pws c) LA LBL j ob LR Hj Hp Hl) as (pz & Az & tz & INZ & Z1 & Z2).
          assert (INZ' : In (pz, Az, tz) (ac_lb F ++ LA ++ LBL))
            by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact INZ).
          pose proof (FRA _ INZ') as D. unfold ab3_addr, ab3_size in D. cbn [fst snd] in D. lia. }
        assert (AR4 : (4 <= length (d_arena d))%nat).
        { pose proof CH as CHL. apply arena_chain_length in CHL. rewrite <- CHL.
          pose proof SCR as (_ & _ & _ & _ & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ELA & _).
          rewrite ELA, length_app. cbn [length]. lia. }
        assert (SLW : forall j : N, (j < 16)%N -> h_p (nthN j (d_h d1) h_empty) <> None ->
                  nthN j (pws c2) 0 <> mv_arena c2 + 16).
        { intros j Hj Hn. rewrite EAR2, PWS2. rewrite EH in Hn.
          destruct (h_p (nthN j (d_h d) h_empty)) as [o|] eqn:Ho; [| contradiction].
          destruct (lib_payload (Some o)) eqn:Hl.
          - destruct (LR_ZSTRM m d (pws c) LA LBL j o LR Hj Ho Hl) as (pz & Az & tz & INZ & Z1 & Z2).
            assert (INZ' : In (pz, Az, tz) (ac_lb F ++ LA ++ LBL))
              by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact INZ).
            pose proof (FRA _ INZ') as D. unfold ab3_addr, ab3_size in D. cbn [fst snd] in D. lia.
          - assert (OB : exists bsz, o = ZO_raw bsz \/ o = ZO_zbuf bsz).
            { destruct o as [b|b|z ds|z st]; cbn in Hl; try discriminate; [exists b; left; reflexivity| exists b; right; reflexivity]. }
            destruct OB as (bsz & OB).
            destruct (LR_BYTES m d (pws c) LA LBL j o bsz LR Hj Ho OB) as (_ & _ & pz & Az & tz & INZ & Z1 & Z2).
            assert (INZ' : In (pz, Az, tz) (ac_lb F ++ LA ++ LBL))
              by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact INZ).
            pose proof (FRA _ INZ') as D. unfold ab3_addr, ab3_size in D. cbn [fst snd] in D. unfold zlength in *. lia. }
         
        cbv beta. cbn [fst snd].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        replace (Z.of_N (lengthN COPY)) with (zlength COPY) by (rewrite lengthN_length; unfold zlength; lia).
        replace (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.keep_nA (zlength bs))) with (wz (zlength COPY))
          by (rewrite NE', ZLC; reflexivity).
        change (wz (A + 16)) with (wz (mv_arena c2 + 16)).
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteC.hput_siteC librep hp AI glob_shzA ZKD ZKI
                    MSETF LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF LR_CLEAR LR_KINDS LR_HP_NONE LR_HP_SOME LR_ZSTRM LR_FILE
                    AM_KILL_DEF AM_KILL_INF
                    F RNG1 d1 s1 m3 c2 ((p, A, 16 + n') :: LA) LBL errv kind (DslZlib.obj_of_kind kind COPY) COPY
                    p (16 + n') (d_arena d) m d (pws c) LBL sp frame);
            [exact AOK| exact FP1| exact MO3| exact DI1| rewrite EP; exact PLP| exact FRM3| exact FSZ| exact SPT| exact SP16
            | unfold ARM_STACK_A, KILL_STACK_A; lia
            | clear - KO; destruct KO as [-> | ->]; unfold DslZlib.obj_of_kind, K_RAW, K_ZBUF; cbn; [left| right]; split; reflexivity
            | exact FBC| exact EA| rewrite ZLC; lia| exact BQ3| exact LPW| exact AR4| exact SLW| cbn [tl]; exact LR
            | exact (eq_sym ET)| exact RA2| exact FRM0]. }
        cbv beta. intros [slot d2] s2 RNG2 ms2 [FPLE2 PO2].
        destruct PO2 as (ra4 & v0 & v1 & v2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & FR4 & fc4 & m4 & dk & cv4
                         & -> & FRM04 & MC4 & FRc4 & PR34 & Eslot & KFR & DIK & Ed2 & DI2 & WMh & PWS4).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ FPLE1 FPLE2)|].    
        cbn [snd].
        eexists ra4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR4, fc4, m4, cv4.
        split; [reflexivity|]. split; [exact FRM04|]. split; [destruct MC4 as (LBL4 & errv4 & MC4'); exists ((p, A, 16 + n') :: LA), LBL4, errv4;
                 split; [exact MC4'| right; exists (p, A, 16 + n'); reflexivity]|]. split; [exact FRc4|].
        split.
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [eapply presF_armA; eassumption|].
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR13| exact PR34]. }
        split; [exact DI2|].
        split; [rewrite Ed2, (kf_eq _ _ KFR); apply mfA_keepK; exact PCFE|].
        split.
        { intros a Ha IB W. apply (WMh a Ha).
          * destruct IB as (b & Hb & Hr). exists b. split; [| exact Hr].
            apply in_app_or in Hb. destruct Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right; right; exact Hb].
          * apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR3). exact (WR2 a Ha IB W). }
         
        assert (HT : d_t dk = d_t d)
          by (rewrite (kf_eq _ _ KFR); unfold u8DA; destruct (d_fe d1 <=? d_pc d1); exact ET).
        split; [rewrite Ed2; exact HT|].
         
        assert (HU : d_h (snd (u8DA d1)) = d_h d) by (unfold u8DA; destruct (d_fe d1 <=? d_pc d1); exact EH).
        assert (HK : d_h dk = set_nthN slot (d_h (snd (u8DA d1))) h_empty)
          by (rewrite (kf_eq _ _ KFR); destruct (snd (u8DA d1)); reflexivity).
        intros j Hj. destruct (N.eq_dec j slot) as [->|NEj].
        { right. split.
          { rewrite Ed2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.d_h_sd_hA.
            destruct (nthN_set_nthN_caseK (d_h dk) slot (hput_eA kind (DslZlib.obj_of_kind kind COPY) (zlength COPY)) h_empty)
              as [E|E]; rewrite E; [| reflexivity].
            cbn. destruct KO as [-> | ->]; reflexivity. }
          intros b Hb Rb. rewrite PWS4 in Rb.
          assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          destruct (nthN_set_nthN_caseK (pws c2) slot (mv_arena c2 + 16) 0) as [E|E]; rewrite E in Rb.
          { rewrite EAR2 in Rb. pose proof (FRA b INb) as D. lia. }
          pose proof (blkA_range AI _ _ _ F LA LBL m b HP INb) as (R1 & _ & _).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia. }
        left. split.
        { rewrite Ed2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.d_h_sd_hA,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.nthN_set_nthN_otherA by exact NEj.
          rewrite HK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.nthN_set_nthN_otherA by exact NEj. rewrite HU. reflexivity. }
        rewrite PWS4, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.nthN_set_nthN_otherA by exact NEj. rewrite PWS2.
        reflexivity.
      +  
        destruct CASE as (-> & -> & V2 & CH2 & SCR2 & HP2 & LR2).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_keepWA.keep_nullA RNG1 x1 (wz (ac_gp F)) (wz RATP_A)
                  x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) kind psrc (ac_lo F));
          [lia| exact FSTK1| exact ST2lo| exact KF2| exact MI2|].
        intros m' -> _. cbv beta. cbn [fst snd].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE1)|].
        eexists x1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m2, c.
        split; [reflexivity|]. split; [exact FRM0|].
        split.
        { cbn [snd]. exists LA, LBL, errv. split; [| left; reflexivity].
          refine (conj V2 (conj REL (conj WF (conj CH2 (conj SCR2 (conj HP2 (conj LR2 (conj AEF2 (conj SO2
                   (conj PAY2 (conj CFG2 (conj IB1 (conj IB2 (conj IB3 (conj ERR2 (conj UP2 (conj MI2 (conj ST2
                   (conj AUX2 (conj RT2 (conj SZ2 (conj SW2 (conj SZV2 (conj GS2 (conj VH2 _))))))))))))))))))))))))).
          split.
          - eapply penvA_m_zkeepA; [exact AOK| exact ZP2| exact HP1| exact HP2| exact PEN1m].
          - eapply penvA_rng_mono; [exact FPLE1| exact PEN1r]. }
        split; [exact FRM2|]. split; [exact PRF2|].
        cbn [snd]. split; [exact DI|]. split; [apply mfA_refl; exact PCFE|].
        split; [exact WR2|]. split; [reflexivity|]. intros j _. left. split; reflexivity.
  Qed.
End KsiteA.
