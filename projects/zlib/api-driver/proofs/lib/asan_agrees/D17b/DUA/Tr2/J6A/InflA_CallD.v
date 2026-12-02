(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_CallD.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 case R and the UWC socket (g-residue,           ): the legs around updatewindow on the
   fake-frame path, for the shared top (      's        cut, note uwc-cut-1853):
   - tail_uwA: the loop left (SLeave) and the model's leave_need is true: lv_tailA's uw branch, to updatewindow's entry,
     with every register the call and the legs after it read;
   - uw_ret_okA: updatewindow returned 0 at lv5_RU: lv_T6okA, then the return block (lv_T7A_fake), a0 = retvA;
   - uw_ret_failA: it returned nonzero: lv_T6fA (mode := MEM), then the return block, a0 = Z_MEM_ERROR.
   r1 (case D,           ): uw_ret_failA's post also keeps gp / tp, as uw_ret_okA's (r2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Infl6B Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMemS6a InflA_Lv5a InflA_Lv6a InflA_Lv7a InflA_LvR0a InflA_LvR3a InflA_LvR4a InflA_LvR5a InflA_LvR6a InflA_LvR7a InflA_LvR8a InflA_CallB.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section CallD.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation NI := (ca_NI v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).

  (** the loop left and updatewindow is called: to its entry *)
  Lemma tail_uwA : forall (RNG : footprint) (w0 : iw) (s : inflate_state) (c : icall) (r : iregs)
                          (R2 : bvmap 5 word) (M2 : word -> option byte),
    IAFP v RNG -> loop_postA v w0 SLeave (mkW s c r) R2 M2 -> ck_tabs_shz0 M2 -> lv_bndA v s c r ->
    needvA v s r = true ->
    exists R' M4 n0 rt,
      mstepsF s6a_segs RNG (mkst R2 (zw pca_leave) M2 s6a_rom) (mkst R' (zw AddrA.f_updatewindow) M4 s6a_rom)
      /\ LMEMA v (mkW (Infl6C.sL (Infl6B.sR s r) (Infl6B.cR c r) r) (cLA v (Infl6B.sR s r) (Infl6B.cR c r) r)
                      (irset_ret (irset_next r n0) rt)) M4
      /\ agree_out (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) M2 M4 /\ (forall x, M2 x <> None -> M4 x <> None)
      (* zlib 1.4 (                 ): the call's ra is x1; after the call the leave reads s1, s5, s3 (left), s11
         (have), s7 (ret) and, for the return block, s0 / s8 / s9; no register holds out, and t5 is not read *)
      /\ getr R' 1 = zw lv5_RU /\ getr R' 2 = zw CSP /\ getr R' 10 = zw ZP /\ getr R' 11 = zw (P0 + ir_put r)
      /\ getr R' 12 = zw (ir_out r - ir_left r)
      /\ getr R' 8 = zw sp /\ getr R' 9 = zw FA /\ getr R' 18 = zw ZP /\ getr R' 19 = zw (ir_left r)
      /\ getr R' 24 = zw (shadow_of NF) /\ getr R' 25 = zw NF /\ getr R' 27 = zw (ir_have r)
      /\ getr R' 21 = zw SHB /\ getr R' 23 = zw (ir_ret r)
      /\ getr R' 3 = getr R0 3 /\ getr R' 4 = getr R0 4.
  Proof.
    intros RNG w0 s c r R2 M2 FP HLP TABS B Hnv.
    destruct HLP as ((n0 & rt & HM) & _ & _ & HRL).
    cbn [wset_r w_s w_c w_r] in HM.
    pose proof HRL as (LF & LV & H23). cbn [w_r] in H23.
    destruct LF as (G2 & G8 & G9 & G18 & G21 & G25 & G24 & G1 & G30 & G28 & G3 & G4 & G10).
    destruct LV as (G26 & G27 & G20 & G19 & G29). cbn [w_r] in G26, G27, G20, G19, G29.
    destruct B as (Hput & Hnx & Hhv & Hlo & Hn & Hout & Hhd & Hbt & Htin & Htout & Htot & Hw & Hfl' & Hck & Hla & Hmd
                   & Hob & Hhv4 & Hret & Hws).
    destruct (lv_tailA v ADLER CRC RNG s c r n0 rt R2 M2 C FP HM HRL TABS Hput Hnx Hhv Hlo Hn Hout Hhd Hbt Htin Htout
                Htot Hw Hfl' Hck Hla Hmd Hob Hhv4 Hret Hws)
      as (M4 & HM4 & AG4 & GR4 & TU & _).
    destruct (TU Hnv) as (R' & MS & U1 & U10 & U11 & U12 & U19 & U16 & U20 & U29 & Fr).
    exists R', M4, n0, rt. split; [exact MS|]. split; [exact HM4|]. split; [exact AG4|]. split; [exact GR4|].
    split; [exact U1|]. split; [rewrite (Fr 2%bv eq_refl); exact G2|]. split; [exact U10|]. split; [exact U11|].
    split; [exact U12|].
    split; [rewrite (Fr 8%bv eq_refl); exact G8|]. split; [rewrite (Fr 9%bv eq_refl); exact G9|].
    split; [rewrite (Fr 18%bv eq_refl); exact G18|]. split; [exact U19|].
    split; [rewrite (Fr 24%bv eq_refl); exact G24|]. split; [rewrite (Fr 25%bv eq_refl); exact G25|].
    split; [rewrite (Fr 27%bv eq_refl); exact G27|].
    split; [rewrite (Fr 21%bv eq_refl); exact G21|]. split; [rewrite (Fr 23%bv eq_refl); exact H23|].
    split; [rewrite (Fr 3%bv eq_refl); exact G3 | rewrite (Fr 4%bv eq_refl); exact G4].
  Qed.

  (** updatewindow returned 0 *)
  Lemma uw_ret_okA : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (rtw : Z) (R : bvmap 5 word)
                            (M : word -> option byte) (flagp : Z),
    IAFP v RNG -> LMEMA v (mkW s c (irset_ret r rtw)) M -> FK = NF -> sp < 2 ^ 47 -> fkfA v M flagp -> fkpA v RNG flagp ->
    0 <= ir_left r <= ir_out r -> ir_out r < 2 ^ 31 -> 0 <= ir_have r <= NI -> - 2 ^ 31 <= ir_ret r < 2 ^ 31 ->
    (* zlib 1.4 (                 ): no t5 and no out register (InflA_LvR4a.lv_T6okA) *)
    getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 24 = zw (shadow_of NF) -> getr R 25 = zw NF ->
    getr R 21 = zw SHB -> getr R 10 = zw 0 -> getr R 19 = zw (ir_left r) ->
    getr R 27 = zw (ir_have r) -> getr R 23 = zw (ir_ret r) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv5_RU) M s6a_rom)
                 (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2))) (lv_memEF M NF (shadow_of NF) flagp) s6a_rom)
      /\ getr R' 2 = zw sp /\ getr R' 10 = zw (retvA v r)
      /\ (forall q o, In (q, o) ia_saved -> getr R' (Z_to_bv 5 q) = getr R0 (Z_to_bv 5 q))
      /\ getr R' 3 = getr R 3 /\ getr R' 4 = getr R 4.   (* r2: gp / tp kept *)
  Proof.
    intros RNG s c r rtw R M flagp FP HM HK Hsp (WNs & C56 & WF) (Hfl & DFS & DFN & AmL & Rfl) Hlo Hout Hhv Hret
      G8 G9 G24 G25 G21 G10 G19 G27 G23.
    destruct (lv_T6okA v RNG s c r rtw R M C FP HM Hlo Hout Hhv Hret G9 G21 G10 G19 G27 G23)
      as (R1 & MS1 & B23 & B10 & Fr1).
    destruct (lv_T7A_fake v RNG s c (irset_ret r rtw) R1 M (retvA v r mod 2 ^ 64) flagp C FP HM HK Hsp WNs C56 Hfl DFS DFN AmL WF Rfl
                ltac:(rewrite (Fr1 8%bv eq_refl); exact G8) ltac:(rewrite (Fr1 24%bv eq_refl); exact G24)
                ltac:(rewrite (Fr1 25%bv eq_refl); exact G25) B10 ltac:(rewrite zw_mod; exact B23)
                ltac:(apply Z.mod_pos_bound; lia))
      as (R' & MS & D2 & D10 & Dsv & DF).
    exists R'. split; [eapply mstepsF_trans; [exact MS1 | exact MS]|].
    split; [exact D2|]. split; [rewrite D10, zw_mod; reflexivity|]. split; [exact Dsv|].
    split; [rewrite (DF 3%bv eq_refl), (Fr1 3%bv eq_refl); reflexivity | rewrite (DF 4%bv eq_refl), (Fr1 4%bv eq_refl); reflexivity].
  Qed.

  (** updatewindow returned nonzero: state->mode := MEM, Z_MEM_ERROR *)
  Lemma uw_ret_failA : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                              (M : word -> option byte) (flagp rv : Z),
    IAFP v RNG -> LMEMA v (mkW s c r) M -> FK = NF -> sp < 2 ^ 47 -> fkfA v M flagp -> fkpA v RNG flagp ->
    0 <= ir_put r <= NO -> 0 <= ir_left r < 2 ^ 31 -> 0 <= rv < 2 ^ 64 -> rv <> 0 ->
    getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 24 = zw (shadow_of NF) -> getr R 25 = zw NF ->
    getr R 21 = zw SHB -> getr R 10 = zw rv -> getr R 19 = zw (ir_left r) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv5_RU) M s6a_rom)
                 (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2)))
                    (lv_memEF (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MEM)) NF (shadow_of NF) flagp) s6a_rom)
      /\ LMEMA v (mkW (iset_mode s MEM) c r) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MEM))
      /\ getr R' 2 = zw sp /\ getr R' 10 = zw (Z_MEM_ERROR mod 2 ^ 64)
      /\ (forall q o, In (q, o) ia_saved -> getr R' (Z_to_bv 5 q) = getr R0 (Z_to_bv 5 q))
      /\ getr R' 3 = getr R 3 /\ getr R' 4 = getr R 4.   (* r1 (case D,           ): gp / tp kept, as uw_ret_okA *)
  Proof.
    intros RNG s c r R M flagp rv FP HM HK Hsp (WNs & C56 & WF) (Hfl & DFS & DFN & AmL & Rfl) Hput Hl Hrv Hrv0
      G8 G9 G24 G25 G21 G10 G19.
    destruct (lv_T6fA v RNG s c r R M rv C FP HM Hput Hl Hrv Hrv0 G9 G21 G10 G19)
      as (R1 & MS1 & HM1 & B23 & B10 & Fr1).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_d_sS v C) as DSS.
    assert (AG : agree_out [(S + 8, 4)] M (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MEM))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
      rewrite length_Z_to_le_bytes'. intros x Hx. cbn [in_franges]. left. cbn in Hx. lia. }
    assert (C56' : cell s6a_segs (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MEM)) (NF + 56) 8 flagp).
    { apply (cell_agree_out _ _ _ _ _ _ _ AG); [| lia | unfold IA_NFR in CN2; lia | exact C56].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. cbn in Hy.
      destruct (DSS y ltac:(lia)) as (_ & _ & N). apply N. unfold IA_NFR. lia. }
    destruct (lv_T7A_fake v RNG (iset_mode s MEM) c r R1 (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MEM))
                (Z_MEM_ERROR mod 2 ^ 64) flagp C FP HM1 HK Hsp
                ltac:(intros x Hx; apply wbytes_grows; exact (WNs x Hx)) C56' Hfl DFS DFN AmL
                ltac:(intros x Hx; apply wbytes_grows; exact (WF x Hx)) Rfl
                ltac:(rewrite (Fr1 8%bv eq_refl); exact G8) ltac:(rewrite (Fr1 24%bv eq_refl); exact G24)
                ltac:(rewrite (Fr1 25%bv eq_refl); exact G25) B10 ltac:(rewrite zw_mod; exact B23)
                ltac:(apply Z.mod_pos_bound; lia))
      as (R' & MS & D2 & D10 & Dsv & DF).
    exists R'. split; [eapply mstepsF_trans; [exact MS1 | exact MS]|].
    split; [exact HM1|]. split; [exact D2|]. split; [exact D10|]. split; [exact Dsv|].
    split; [rewrite (DF 3%bv eq_refl), (Fr1 3%bv eq_refl); reflexivity | rewrite (DF 4%bv eq_refl), (Fr1 4%bv eq_refl); reflexivity].
  Qed.
End CallD.
End FXG.
