(*         (ZIB_A DIST,           ;          , g-residue's cut       ): the two "invalid" exits of LEN's distance part
   and the far check over the walk's relation on the dsl ASan image (the twin of                 ):
   - ds_badA: an invalid distance code, from ds_E (a1 = op & 64 <> 0; IbA_DistExt1a.dx_inv, dx_bad): strm->msg, mode
     = BAD, to the dispatch, with ib_arm_post's BOk;
   - df_armA: the check, from dist_F (a2 = &offset; IbA_DistFar1a.df_check), against P's model dist_check
     (J6BP/IbA_Dist0p): MATCH's head dist_M with IbA_DistSa.dkc_pre when the offset is in reach, else
     IbA_DistFar1a.df_bad to the dispatch with BOk.
   The BAD stores keep IBMEM by IbMem6a.ibmem_sstore, as g-residue's IbA_LenLit2a.ll_arm_badA does. NEW.
   zlib 1.4 (G, subagent of           ,           ): the registers at ds_E and dist_F are IBFIX and
   IbA_Sto6a.IBVARS3S, s10 (x26) the in() pointer, s3 left; a BAD exit loads a2 := put's spill (frame 296: a premise
   here) and passes the dispatch's rejoin, which writes left to frame 392 (IbMem6a.ibmem_f400), so ib_arm_post's BOk
   gets IBVARS (a2 = W + put) and the frame 392 cell. df_armA also takes s4 (the shadow address of state->length)
   and the frame 296 cell, for dkc_pre's fields dkc_s4 / dkc_f296. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym0p IbA_Dist0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbFp6a IbA_Sto6a IbA_DistSym2a IbA_DistExt1a IbA_DistFar1a IbA_DistSa.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].

(* a Prop lia does not look into *)
Definition hd3 (P : Prop) : Prop := P.

(* Z.land below its right operand (I6S/S_It0's land_le_l / land_le_r) *)
Lemma land_le_l_d : forall a b, 0 <= a -> 0 <= b -> Z.land a b <= a.
Proof.
  intros a b Ha Hb.
  pose proof (Z.add_lor_land (Z.ldiff a b) (Z.land a b)) as Hal.
  rewrite Z.lor_ldiff_and in Hal.
  assert (Hand : Z.land (Z.ldiff a b) (Z.land a b) = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.ldiff_spec, Z.land_spec, Z.bits_0.
    destruct (Z.testbit a i), (Z.testbit b i); reflexivity. }
  rewrite Hand in Hal.
  assert (0 <= Z.ldiff a b) by (apply Z.ldiff_nonneg; lia). lia.
Qed.
Lemma land_le_r_d : forall a b, 0 <= a -> 0 <= b -> Z.land a b <= b.
Proof. intros. rewrite Z.land_comm. apply land_le_l_d; assumption. Qed.

(* IbA_LenLit2a's tactics *)
Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  end.
Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Local Ltac cellsthru :=
  lazymatch goal with
  | |- cells _ (wbytes _ (zw _) _) _ _ _ _ _ =>
      apply cells_write_other; [cellsthru | ..]; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia_nd
  | |- cells _ _ _ _ _ _ _ => assumption
  end.
Local Ltac mfc :=
  split; [intros ? ?; repeat apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes;
  first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia_nd].
Local Ltac hoc :=
  intros ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes;
  first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia_nd].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit v1 (            , shared with         ): TEXT-LOCAL symexF access-goal fast path, word for word the
   replay-free         IbA_Cl1a.v hooks (its l.41-83). Profile of IbA_DistSym2a.ds_link (round p6): symexF_acc 60% of the
   sentence (250 calls, every rng fact tried with lia). The hooks try only the rng fact whose base occurs in the address. *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
Section Bad.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)). Local Abbreviation CP := (bc_CP v).
  Local Abbreviation W := (bc_W v). Local Abbreviation WN := (bc_WN v). Local Abbreviation ZP := (bc_ZP v).

  (** the msg + mode = BAD stores keep IBMEM for the state dt_badw leaves *)
  Lemma ibmem_dbadA : forall (b : ibst) (I0 : Z) (M : word -> option byte) (m a : Z),
    IBMEM v b I0 M ->
    IBMEM v (bset_w b (dt_badw m (b_w b))) I0
      (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 a)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)).
  Proof using C.
    intros b I0 M m a HM.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS. pose proof (bx_d_ZW v C) as DZW.
    pose proof (ibmem_sf v _ I0 M HM) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    apply (ibmem_sstore v b _ I0 M _ C HM).
    - intros x Hx; apply wbytes_grows, wbytes_grows, Hx.
    - hoc.
    - unfold ib_sfields. cbn [dt_badw wset_s wset_c w_s iset_mode is_mode is_last is_wsize is_whave is_window].
      split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
      split; [intros Hd; unfold BAD, LEN in Hd; lia|].
      apply (ibarrs_same v (w_s (b_w b))); [reflexivity .. |]. arrs_w Sarrs.
    - exists a. cthru.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  (** an invalid distance code: from ds_E (a1 = op & 64 <> 0) to the dispatch *)
  Lemma ds_badA : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (op : Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS3S (b_w b) R -> getr R 26 = zw AddrA.f_ib_in ->
    getr R 19 = zw (ir_left (w_r (b_w b))) ->
    getr R 11 = zw (Z.land op 64) -> Z.land op 64 <> 0 -> 0 <= op < 256 ->
    cell s6a_segs M (FA + 296) 8 (W + ir_put (w_r (b_w b))) -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 31 ->
    0 <= ir_put (w_r (b_w b)) <= WN ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw ds_E) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
      /\ ib_arm_post v (BOk unit tt (bset_w b (dt_badw MSG_invalid_distance_code (b_w b)))) M R' M' pcb_disp.
  Proof using C FP.
    intros b I0 R M op HM HF HV G25 G22 G11 H64 Hop C296 Hl Hp.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : hd3 (S + 7176 <= FA \/ FA + 472 <= S)).
    { unfold hd3. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : hd3 (ZP + 112 <= FA \/ FA + 472 <= ZP)).
    { unfold hd3. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (bx_d_ZS v C) as DZS.
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    assert (L64 : 0 <= Z.land op 64 <= 64) by (split; [apply Z.land_nonneg; lia | apply land_le_r_d; lia]).
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    destruct (dx_inv RNG M R op G11 H64 ltac:(lia)) as (R0 & MS0 & FR0).
    unfold hd3 in DSF, DZF.
    destruct (dx_bad RNG M R0 FA S ZP (W + ir_put (w_r (b_w b))) (ir_left (w_r (b_w b)))
                ltac:(rewrite FR0; exact F9) ltac:(rewrite FR0; exact G22) ltac:(lia) ltac:(lia) CS3 ltac:(lia) CZ3
                ltac:(lia) Hl
                DSF DZS DZF Am_S Am_Z AmF C296 ltac:(fsl Hfr) ShZ ltac:(fsl Hfr) ltac:(fsl Hfr) Sh8 ltac:(fsl Hfr)
                ltac:(fsl Hfr)
                ltac:(intros x Hx; apply (bm_map_Z _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_ZP v RNG FP) (fp_shZP v RNG FP C))
      as (R1 & MS1 & R1_12 & FR1).
    exists R1, (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_infback____str__10)) (zw (S + 8))
                               (Z_to_le_bytes 4 BAD)) (zw (FA + 392)) (Z_to_le_bytes 8 (ir_left (w_r (b_w b))))).
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS1)|].
    pose proof (bx_d_ZW v C) as DZW. pose proof (bx_d_SW v C) as DSW.
    split; [mfc|].
    split; [reflexivity|].
    split; [exists I0; apply (ibmem_f400 v _ I0 _ _ C); apply ibmem_dbadA; exact HM|].
    cbn [b_w bset_w].
    split.
    { split; [unfold IBFIX; keepr; rewrite !FR0; exact HF|]. split; [keepr; rewrite !FR0; exact G25|].
      cbn [dt_badw wset_s wset_c w_r]. keepr. rewrite !FR0. exact G22. }
    split.
    { unfold IBVARS. cbv zeta. cbn [dt_badw wset_s wset_c w_r]. keepr. rewrite !FR0.
      destruct HV as (V27 & V18 & V21). split; [exact V27|]. split; [exact V18|]. split; [exact V21 | exact R1_12]. }
    cbn [dt_badw wset_s wset_c w_r]. apply cell_write_same; lia.
  Qed.

  (** the check: from dist_F to MATCH's head (dkc_pre), or to "invalid distance too far back" *)
  Lemma df_armA : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS3S (b_w b) R -> getr R 26 = zw AddrA.f_ib_in ->
    getr R 19 = zw (ir_left (w_r (b_w b))) ->
    getr R 12 = zw (S + 112) -> is_mode (w_s (b_w b)) = LEN ->
    cell s6a_segs M (S + 108) 4 (is_length (w_s (b_w b))) -> cell s6a_segs M (S + 112) 4 (is_offset (w_s (b_w b))) ->
    cell s6a_segs M (FA + 336) 8 ((S + 112) / 2 ^ 3 + 2147450880) ->
    getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (FA + 296) 8 (W + ir_put (w_r (b_w b))) ->
    3 <= is_length (w_s (b_w b)) <= 258 -> 1 <= is_offset (w_s (b_w b)) < 2 ^ 31 -> dist_factsA v b ->
    match dist_check (b_w b) with
    | ARun true w' => w' = b_w b
        /\ exists R', mstepsF s6a_segs RNG (mkst R (zw dist_F) M s6a_rom) (mkst R' (zw dist_M) M s6a_rom)
             /\ dkc_pre v b I0 R' M
    | ARun false w' => exists R' M', mstepsF s6a_segs RNG (mkst R (zw dist_F) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
        /\ ib_arm_post v (BOk unit tt (bset_w b w')) M R' M' pcb_disp
    | _ => False
    end.
  Proof using C FP.
    intros b I0 R M HM HF HV G25 G22 G12 Hm C92 C96 C336 G20 C296 Hlen Hoff DF.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : hd3 (S + 7176 <= FA \/ FA + 472 <= S)).
    { unfold hd3. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : hd3 (ZP + 112 <= FA \/ FA + 472 <= ZP)).
    { unfold hd3. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (bx_d_ZS v C) as DZS.
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    pose proof (ibmem_sf v _ I0 M HM) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    destruct DF as [Din Dhold Dbits Dwl Dwb Dput Dleft Dpl Dws Dwh Din0 Dinl Dout Dcalls].
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    unfold hd3 in DSF, DZF.
    destruct (Z_le_gt_dec (is_offset (w_s (b_w b)))
                          (df_lim (is_wsize (w_s (b_w b))) (is_whave (w_s (b_w b))) (ir_left (w_r (b_w b)))))
      as [Ok|Far].
    - (* in reach: MATCH's head *)
      assert (Ok' : is_offset (w_s (b_w b))
                    <= is_wsize (w_s (b_w b))
                       - (if is_whave (w_s (b_w b)) <? is_wsize (w_s (b_w b)) then ir_left (w_r (b_w b)) else 0))
        by exact Ok.
      rewrite (check_ok (b_w b) Ok').
      split; [reflexivity|].
      destruct (df_check RNG M R FA S (is_offset (w_s (b_w b))) (is_wsize (w_s (b_w b))) (is_whave (w_s (b_w b)))
                  (ir_left (w_r (b_w b))) F9 G12 G22 F24 ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(lia) DSF Am_S AmF ZS C336 ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr)
                  C96 Sws Swh (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
        as (R1 & MS1 & FR1).
      rewrite (proj2 (Z.leb_le _ _) Ok) in MS1.
      exists R1. split; [exact MS1|].
      constructor.
      + exact HM.
      + unfold IBFIX. keepr. exact HF.
      + keepr. exact G25.
      + unfold IBVARS3S. keepr. exact HV.
      + keepr. exact G22.
      + exact Hm.
      + exact C92.
      + exact C96.
      + exact C336.
      + keepr. exact G20.
      + exact C296.
      + exact Hlen.
      + lia.
      + exact Ok'.
      + constructor; assumption.
    - (* too far back: strm->msg, mode = BAD, the dispatch *)
      apply Z.gt_lt in Far.
      rewrite (check_bad (b_w b) ltac:(unfold df_lim in Far; lia)).
      destruct (df_check RNG M R FA S (is_offset (w_s (b_w b))) (is_wsize (w_s (b_w b))) (is_whave (w_s (b_w b)))
                  (ir_left (w_r (b_w b))) F9 G12 G22 F24 ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(lia) DSF Am_S AmF ZS C336 ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr)
                  C96 Sws Swh (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
        as (R0 & MS0 & FR0).
      rewrite (proj2 (Z.leb_gt _ _) Far) in MS0.
      destruct (df_bad RNG M R0 FA S ZP (W + ir_put (w_r (b_w b))) (ir_left (w_r (b_w b)))
                  ltac:(rewrite FR0 by reflexivity; exact F9) ltac:(rewrite FR0 by reflexivity; exact G22)
                  ltac:(lia) ltac:(lia) CS3 ltac:(lia) CZ3 ltac:(lia) ltac:(lia)
                  DSF DZS DZF Am_S Am_Z AmF C296 ltac:(fsl Hfr) ShZ ltac:(fsl Hfr) ltac:(fsl Hfr) Sh8 ltac:(fsl Hfr)
                  ltac:(fsl Hfr)
                  ltac:(intros x Hx; apply (bm_map_Z _ _ _ _ HM); lia)
                  ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                  ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_ZP v RNG FP) (fp_shZP v RNG FP C))
        as (R1 & MS1 & R1_12 & FR1).
      exists R1, (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_infback____str__11)) (zw (S + 8))
                                 (Z_to_le_bytes 4 BAD)) (zw (FA + 392)) (Z_to_le_bytes 8 (ir_left (w_r (b_w b))))).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS1)|].
      pose proof (bx_d_ZW v C) as DZW. pose proof (bx_d_SW v C) as DSW.
      split; [mfc|].
      split; [reflexivity|].
      split; [exists I0; apply (ibmem_f400 v _ I0 _ _ C); apply ibmem_dbadA; exact HM|].
      cbn [b_w bset_w].
      split.
      { split; [unfold IBFIX; keepr; exact HF|]. split; [keepr; exact G25|].
        cbn [dt_badw wset_s wset_c w_r]. keepr. exact G22. }
      split.
      { unfold IBVARS. cbv zeta. cbn [dt_badw wset_s wset_c w_r]. keepr.
        destruct HV as (V27 & V18 & V21). split; [exact V27|]. split; [exact V18|]. split; [exact V21 | exact R1_12]. }
      cbn [dt_badw wset_s wset_c w_r]. apply cell_write_same; lia.
  Qed.
End Bad.
End FXG.
