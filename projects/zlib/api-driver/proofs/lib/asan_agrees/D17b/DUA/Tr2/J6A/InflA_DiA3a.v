(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (1 next, 0 index) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_DiA3a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): DIST over the walk relation, part 3: the
   common tail (+0x3730) against J6U/InflA_Dist3.dist_res here BK s c r (r = the C locals before here.bits drop; the
   memory's back is swrap32 BK, which the tail moves to swrap32 (BK + here.bits)):
   - op & 64 = 0: InflA_Di3a.idtail_dx (back, offset := val, extra := op & 15, mode := DISTEXT) into DISTEXT's body,
     then InflA_DeA1a.de_bodyA;
   - op & 64: idtail_bad (back, next to frame 496, msg, mode := BAD) to the dispatch head, then ia_head_entryN. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateArms Inflate
  InflateInv InflateInvC InflateInvRun InflateInvTab InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflA_Dist3 InflA_Distext3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_De1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_DeA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Di2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Di3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module DF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Dist3.
Module DX := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Distext3.InflA_Distext2.

(* a fact hidden from lia *)
Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
(* a cell no store of a chain into the state block touches *)
(*                speed edit (proof only): the last side goal tries the hidden mhd facts oldest first, then plain
   lia (was: lia first, then newest first); the same attempts in another order *)
Local Ltac cwo :=
  lazymatch goal with
  | |- cell _ (wbytes _ _ _) _ _ _ =>
      apply cell_write_other; [cwo | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                              | rewrite length_Z_to_le_bytes;
                                first [ match reverse goal with H : mhd ?P |- _ =>
                                                let A := fresh in assert (A : P) by exact H; lia end | lia ] ]
  | |- cell _ _ _ _ _ => assumption
  end.

Section TailA.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Lemma dist_tailA : forall s c r R R0 M BK here,
    is_mode s = DIST -> DF.dist_facts (iaU v) s c -> RINV NI NO r ->
    term_ok DISTS 15 here = true -> code_bits here <= ir_bits r ->
    LMEMAN v (mkW (iset_back s (swrap32 BK)) c r) M -> LXA v (mkW s c r) -> LFIXA v R0 ->
    (forall q, reg_in q [22; 5; 6; 1; 11; 12; 13; 14; 15; 16; 17; 19; 26; 27; 20; 23; 31; 28; 29; 7]%bv = false ->
       getr R q = getr R0 q) ->
    cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    getr R 13 = zw (code_bits here) -> getr R 14 = zw (ir_bits r) -> getr R 20 = zw (ir_hold r) ->
    getr R 12 = zw (code_op here) -> getr R 6 = zw (code_val here) -> getr R 26 = zw (I0 + ir_next r) ->
    getr R 27 = zw (ir_have r) -> getr R 17 = zw (S + 7164) -> getr R 1 = zw (S + 8) -> getr R 23 = zw (S + 116) ->
    getr R 29 = zw (ir_left r) -> getr R 31 = zw (S + 108) -> getr R 28 = zw (S + 28) -> getr R 7 = zw (S + 56) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw idi_T) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (DF.dist_res here BK s c r) R' M' pc'
      /\ res_frameN v (mkW s c r) M (DF.dist_res here BK s c r) M'.
  Proof using C FP.
    intros s c r R R0 M BK here Hm HD RI Hterm Hhb HMN HX HF0 Hfr0 C504 G13 G14 G26 G12 G6 G21 G24 G17 G1 G27 G30 G28
      G29 G31 N4.
    pose proof HD as HD0.
    destruct HD0 as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & _ & _).
    change (InflCtx6.cv_WN (iaU v)) with WN in Hwl, Hws, Hwb.
    change (InflCtx6.cv_NI (iaU v)) with NI in CI. change (InflCtx6.cv_NO (iaU v)) with NO in CI.
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW (iset_back s (swrap32 BK)) c (irset_next r n0)) M) by exact HM0. clear HM0.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS; hide Hws.
    pose proof HF0 as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof RI as RI0. InflArmLib6.open_rinv RI0. InflArmLib6.open_cinv CI.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    (* the entry's facts *)
    unfold term_ok in Hterm. cbv beta iota zeta in Hterm.
    pose proof (code_bits_range here) as Rb. pose proof (code_val_range here) as Rv. pose proof (code_op_range here) as
      Ro.
    assert (Hhb1 : 1 <= code_bits here <= 15)
      by (apply andb_prop in Hterm as [Hb' _]; apply andb_prop in Hb' as [Hb1 Hb2];
          apply Z.leb_le in Hb1; apply Z.leb_le in Hb2; lia).
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_back s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CBK. cbn [iset_head is_back iset_back] in CBK.
    assert (Hsw : - 2 ^ 31 <= swrap32 BK < 2 ^ 31) by (unfold swrap32, two31; rewrite wrap32_mod;
      Z.div_mod_to_equations; lia).
    assert (CBK' : cell s6a_segs M (S + 7164) 4 (swrap32 BK mod 2 ^ 32)).
    { apply (cell_mod s6a_segs M _ 4 (swrap32 BK)); [exact CBK|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia.
      }
    assert (Hbm : 0 <= swrap32 BK mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (C208 : cell s6a_segs M (FA + 200) 8 (S + 112)) by fsl FS.
    assert (C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48)) by fsl FS.
    assert (C488 : cell s6a_segs M (FA + 472) 8 BAD) by fsl FS.
    assert (H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880))
      by (rewrite Hfr0 by reflexivity; rewrite F22, shadow_of_div; reflexivity).
    assert (H9 : getr R 9 = zw FA) by (rewrite Hfr0 by reflexivity; exact F9).
    assert (H25 : getr R 21 = zw 2147450880) by (rewrite Hfr0 by reflexivity; exact F25).
    (* the model's back after here.bits *)
    set (bk' := swrap32 (BK + code_bits here)).
    assert (Ebk : Z_to_le_bytes 4 (szwrap 32 (swrap32 BK mod 2 ^ 32) + code_bits here) = Z_to_le_bytes 4 bk').
    { rewrite InflArmLib6.szwrap32_of_mod32 by lia. subst bk'.
      rewrite <- DF.swrap32_add_l. rewrite DX.le4_swrap32. reflexivity. }
    set (r' := DF.rdrop r (code_bits here)).
    destruct (InflateInvRun.RINV_drop NI NO ltac:(lia) ltac:(lia) r (code_bits here) RI ltac:(lia)) as (EW & RId).
    assert (RI' : RINV NI NO r') by (subst r'; unfold DF.rdrop; rewrite EW; exact RId).
    assert (Eh' : ir_hold r' = Z.shiftr (ir_hold r) (code_bits here)) by reflexivity.
    assert (Eb' : ir_bits r' = ir_bits r - code_bits here) by (subst r'; cbn [DF.rdrop ir_bits irset_bits irset_hold];
      exact EW).
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    unfold DF.dist_res. fold r'. fold bk'.
    destruct (Z.eqb_spec (Z.land (code_op here) 64) 0) as [E64|N64]; cbn [negb].
    - (* op & 64 = 0: on into DISTEXT *)
      apply andb_prop in Hterm as [_ Hd]. apply orb_prop in Hd as [Hd|Hd].
      2:{ exfalso. apply andb_prop in Hd as [Hd _]. apply andb_prop in Hd as [Hd _]. cbn [negb] in Hd.
          first [discriminate Hd | apply negb_true_iff in Hd; rewrite (proj2 (Z.eqb_eq _ _) E64) in Hd; discriminate
            Hd]. }
      apply andb_prop in Hd as [Hd Hv2]. apply andb_prop in Hd as [Hd Hv1]. apply andb_prop in Hd as [Ho1 Ho2].
      apply Z.leb_le in Ho1, Ho2, Hv1, Hv2. rewrite Z.shiftl_1_l in Hv2.
      assert (Eex : Z.land (code_op here) 15 = code_op here - 16).
      { change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16. Z.div_mod_to_equations. lia. }
      assert (Eex4 : code_op here mod 2 ^ 4 = Z.land (code_op here) 15)
        by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
      destruct (idtail_dx M R FA S ZP (I0 + ir_next r) (code_bits here) (ir_bits r) (ir_hold r) (code_op here)
                  (code_val here) (swrap32 BK mod 2 ^ 32) RNG G17 G13 G14 G12 G6 G26 G21 G1 G27 H22 H9 H25 FA0
                  ltac:(lia) ltac:(lia) ltac:(lia) Rhold64 ltac:(lia) ltac:(lia) ltac:(lia) Hbm DSF DZF DZS AmF AmS AmZ
                  ZS ZZ CBK' C208 C224 C488 ltac:(intros x Hx; apply WW; right; left; lia)
                  ltac:(intros x Hx; apply WW; left; lia) ltac:(intros x Hx; apply WW; right; right; lia)
                  Rf Rs Rsh Rz Rzsh E64)
        as (R1 & Ms1 & T26 & T19 & T7 & T12 & Tfr).
      unfold idtail_dx_mem in Ms1. rewrite Ebk, Eex4 in Ms1. replace (BAD + -6) with DISTEXT in Ms1 by (unfold DISTEXT,
        BAD; reflexivity).
      (* LMEMAN for the DISTEXT state *)
      set (s1 := iset_back s bk').
      set (s2 := iset_mode (iset_extra (iset_offset s1 (code_val here)) (Z.land (code_op here) 15)) DISTEXT).
      pose proof (lmemA_upd_back v (mkW (iset_back s (swrap32 BK)) c (irset_next r n0)) M bk' C HM
                    ltac:(cbn [w_r ir_put irset_next]; lia)) as K1.
      cbn [wset_s w_s w_c w_r] in K1. rewrite DF.iset_back_back in K1. fold s1 in K1.
      pose proof (lmemA_upd_offset v (mkW s1 c (irset_next r n0)) _ (code_val here) C K1
                    ltac:(cbn [w_r ir_put irset_next]; lia)) as K2.
      cbn [wset_s w_s w_c w_r] in K2.
      pose proof (lmemA_upd_extra v (mkW (iset_offset s1 (code_val here)) c (irset_next r n0)) _
                    (Z.land (code_op here) 15) C K2 ltac:(cbn [w_r ir_put irset_next]; lia)) as K3.
      cbn [wset_s w_s w_c w_r] in K3.
      pose proof (lmemA_upd_mode v (mkW (iset_extra (iset_offset s1 (code_val here)) (Z.land (code_op here) 15)) c
                    (irset_next r n0)) _ DISTEXT C K3 ltac:(cbn [w_r ir_put irset_next]; lia)) as K4.
      cbn [wset_s w_s w_c w_r] in K4. fold s2 in K4.
      set (M1 := wbytes (wbytes (wbytes (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk')) (zw (S + 112))
                                        (Z_to_le_bytes 4 (code_val here)))
                                (zw (S + 116)) (Z_to_le_bytes 4 (Z.land (code_op here) 15)))
                        (zw (S + 8)) (Z_to_le_bytes 4 DISTEXT)) in *.
      assert (HMN1 : LMEMAN v (mkW s2 c r') M1).
      { exists n0. exact (lmemA_rset v (mkW s2 c (irset_next r n0)) (irset_next r' n0) M1 K4 eq_refl eq_refl eq_refl
                            eq_refl). }
      assert (HX1 : LXA v (mkW s2 c r')).
      { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r _ c r' HXu); subst s2 s1 r';
          cbn [is_mode iset_mode iset_back iset_offset iset_extra is_wrap is_wbits is_flags is_havedict is_back ir_in
               ir_ret DF.rdrop irset_bits irset_hold];
          try reflexivity; rewrite ?Hm.
        all: first [ reflexivity | exact Xret | exact Xmsg | unfold DIST, HEAD; discriminate
                   | unfold DIST, BAD; discriminate | unfold InflCtx6.live_mode, DISTEXT, SYNC; discriminate
                   | unfold InflCtx6.bk_ok, DISTEXT, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (HF1 : LFIXA v R1).
      { unfold LFIXA. repeat split.
        all: first [ exact T7 | rewrite Tfr by reflexivity; first [assumption | rewrite Hfr0 by reflexivity; assumption]
          ]. }
      assert (HV1 : LVARSA v (mkW s2 c r') R1).
      { unfold LVARSA. cbn [w_r]. rewrite Eh', Eb'. subst r'. cbn [DF.rdrop ir_next ir_have ir_left irset_bits
        irset_hold].
        split; [rewrite Tfr by reflexivity; exact G21|]. split; [rewrite Tfr by reflexivity; exact G24|].
        split; [rewrite T26, Z.shiftr_div_pow2 by lia; reflexivity|]. split; [exact T19|].
        rewrite Tfr by reflexivity. exact G30. }
      assert (C504' : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (subst M1; cwo).
      assert (HD2 : DX.distext_facts (iaU v) s2 c r').
      { unfold DX.distext_facts. subst s2 s1. cbn [is_sane is_length is_offset is_extra is_back is_whave is_wsize
                                                    is_wnext is_window iset_mode iset_extra iset_offset iset_back].
        change (InflCtx6.cv_WN (iaU v)) with WN. change (InflCtx6.cv_NI (iaU v)) with NI.
        change (InflCtx6.cv_NO (iaU v)) with NO.
        assert (Hws' : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws.
        assert (Hsw2 : - 2 ^ 31 <= bk' < 2 ^ 31)
          by (subst bk'; unfold swrap32, two31; rewrite wrap32_mod; Z.div_mod_to_equations; lia).
        rewrite Z.shiftl_1_l, Eex.
        split; [exact Hsane|]. split; [exact Hlen|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [exact Hsw2|]. split; [exact Hwh|]. split; [exact Hwn|]. split; [exact Hwl|]. split; [exact Hws'|].
        split; [exact Hwb|]. split; [exact RI' | exact CI]. }
      destruct (de_bodyA v C RNG FP s2 c r' R1 M1 eq_refl HD2 HMN1 HX1 HF1 HV1 C504'
                  ltac:(rewrite T12, Eex4; reflexivity) ltac:(subst r'; cbn [DF.rdrop ir_next irset_bits irset_hold]; lia))
        as (R' & M' & pc' & Ms2 & HPOST & HFR).
      assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M1).
      { subst M1.
        apply (MFRAMEAN_trans v _ (ir_put r) _ _
                 (wbytes (wbytes (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk')) (zw (S + 112))
                                 (Z_to_le_bytes 4 (code_val here)))
                         (zw (S + 116)) (Z_to_le_bytes 4 (Z.land (code_op here) 15)))); [|mfw].
        apply (MFRAMEAN_trans v _ (ir_put r) _ _
                 (wbytes (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk')) (zw (S + 112))
                         (Z_to_le_bytes 4 (code_val here)))); [|mfw].
        apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk'))); mfw. }
      exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
      split.
      + apply (arm_postA_chainD v (mkW s c r) (mkW s2 c r') M M1 _ R' M' pc' HPOST);
          [subst s2 s1; split; [reflexivity | split; reflexivity] |].
        cbn [w_r]. subst r'. cbn [DF.rdrop ir_put irset_bits irset_hold]. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + apply (res_frameN_chain v (mkW s c r) (mkW s2 c r') M M1 _ M' HFR).
        cbn [w_r]. subst r'. cbn [DF.rdrop ir_put irset_bits irset_hold]. exact MFN.
    - (* op & 64: invalid distance code *)
      destruct (idtail_bad M R FA S ZP (I0 + ir_next r) (code_bits here) (ir_bits r) (ir_hold r) (code_op here)
                  (code_val here) (swrap32 BK mod 2 ^ 32) RNG G17 G13 G14 G12 G6 G26 G21 G1 G27 H22 H9 H25 FA0
                  ltac:(lia) ltac:(lia) ltac:(lia) Rhold64 ltac:(lia) ltac:(lia) ltac:(lia) Hbm DSF DZF DZS AmF AmS AmZ
                  ZS ZZ CBK' C208 C224 C488 ltac:(intros x Hx; apply WW; right; left; lia)
                  ltac:(intros x Hx; apply WW; left; lia) ltac:(intros x Hx; apply WW; right; right; lia)
                  Rf Rs Rsh Rz Rzsh N64)
        as (R1 & Ms1 & T26 & T19 & T7 & Tfr).
      unfold idtail_bad_mem in Ms1. rewrite Ebk in Ms1.
      set (s1 := iset_back s bk').
      pose proof (lmemA_upd_back v (mkW (iset_back s (swrap32 BK)) c (irset_next r n0)) M bk' C HM
                    ltac:(cbn [w_r ir_put irset_next]; lia)) as K1.
      cbn [wset_s w_s w_c w_r] in K1. rewrite DF.iset_back_back in K1. fold s1 in K1.
      pose proof (lmemA_next v (mkW s1 c (irset_next r n0)) r' _ C K1 eq_refl eq_refl eq_refl
                    ltac:(cbn [w_r ir_put irset_next]; lia)) as K2.
      cbn [wset_r w_s w_c w_r] in K2.
      pose proof (lmemA_msg v (mkW s1 c r') _ MSG_invalid_distance_code IA_MSG_DC C K2
                    ltac:(cbn [w_r]; subst r'; cbn [DF.rdrop ir_put irset_bits irset_hold]; lia)
                    ltac:(right; vm_compute; left; reflexivity)) as K3.
      cbn [wset_c w_s w_c w_r] in K3.
      pose proof (lmemA_upd_mode v (mkW s1 (icset_msg c MSG_invalid_distance_code) r') _ BAD C K3
                    ltac:(cbn [w_r]; subst r'; cbn [DF.rdrop ir_put irset_bits irset_hold]; lia)) as K4.
      cbn [wset_s w_s w_c w_r] in K4.
      assert (HX1 : LXA v (mkW (iset_mode s1 BAD) (icset_msg c MSG_invalid_distance_code) r')).
      { apply LXA_U. apply (InflArmLib6.LX_step0 (iaU v) s c r _ _ r' HXu); subst s1 r';
          cbn [is_mode iset_mode iset_back is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret ic_msg icset_msg
               DF.rdrop irset_bits irset_hold];
          try reflexivity; rewrite ?Hm.
        all: first [ reflexivity | exact Xret
                   | lazymatch goal with |- (-1 <= _ <= 27) => unfold MSG_invalid_distance_code; lia end
                   | unfold DIST, HEAD; discriminate | unfold DIST, BAD; discriminate
                   | unfold InflCtx6.live_mode, BAD, SYNC; discriminate
                   | unfold InflCtx6.bk_ok, BAD, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (HF1 : LFIXA v R1).
      { unfold LFIXA. repeat split.
        all: first [ exact T7 | rewrite Tfr by reflexivity; first [assumption | rewrite Hfr0 by reflexivity; assumption]
          ]. }
      destruct (ia_head_entryN v C RNG (mkW (iset_mode s1 BAD) (icset_msg c MSG_invalid_distance_code) r') R1 _ FP K4
                  HX1 HF1
                  ltac:(cbn [w_r]; subst r'; cbn [DF.rdrop ir_have irset_bits irset_hold];
                        rewrite Tfr by reflexivity; exact G24)
                  ltac:(cbn [w_r]; rewrite Eh', T26, Z.shiftr_div_pow2 by lia; reflexivity)
                  ltac:(cbn [w_r]; rewrite Eb'; exact T19)
                  ltac:(cbn [w_r]; subst r'; cbn [DF.rdrop ir_left irset_bits irset_hold];
                        rewrite Tfr by reflexivity; exact G30)
                  ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, BAD, MEM; lia)
                  ltac:(cbn [w_r]; subst r'; cbn [DF.rdrop ir_put irset_bits irset_hold]; lia)
                  ltac:(cbn [w_r]; subst r'; cbn [DF.rdrop ir_next irset_bits irset_hold]; lia))
        as (R2 & M2 & Ms2 & HE2 & MF2).
      assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M2).
      { eapply MFRAMEAN_trans; [| exact MF2]. cbn [w_r]. subst r'. cbn [DF.rdrop ir_put irset_bits irset_hold].
        apply (MFRAMEAN_trans v _ (ir_put r) _ _
                 (wbytes (wbytes (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk')) (zw (FA + 496))
                                 (Z_to_le_bytes 8 (I0 + ir_next r)))
                         (zw (ZP + 48)) (Z_to_le_bytes 8 IA_MSG_DC))); [|mfw].
        apply (MFRAMEAN_trans v _ (ir_put r) _ _
                 (wbytes (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk')) (zw (FA + 496))
                         (Z_to_le_bytes 8 (I0 + ir_next r)))); [|mfw].
        apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk'))); mfw. }
      exists R2, M2, (pca_arm (is_mode (iset_mode s1 BAD))).
      split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
      split.
      + cbn [arm_postA w_s w_r]. split; [reflexivity|]. split; [exact HE2|].
        split; [subst s1; split; [reflexivity | split; reflexivity]|].
        subst r'. cbn [DF.rdrop ir_put irset_bits irset_hold]. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + cbn [res_frameN w_r]. subst r'. cbn [DF.rdrop ir_put irset_bits irset_hold]. exact MFN.
  Qed.
End TailA.
End FXG.
