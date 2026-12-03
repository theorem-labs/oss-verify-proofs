(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                  , after build a3: itc_at's frame range at the laid InflA_G4Sa.itcall_ia's literal (7144 - 792 = 7160 - 808 = 6352) (2) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_ClR9a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): CODELENS over the relation, part 9: the loop's end, from iclE at
   icl_E (+0x1b18), on InflA_Cl6a's walks, against J6U's cd_after.
   - lens[256] = 0: "invalid code -- missing end-of-block", to BAD's arm (cle_noeob: the message, mode = BAD, the
     dispatch head; bad_head, the head with HP over MFRAMEA0). Frame 496 already holds next at 1.4 (LMEMA).
   - lens[256] <> 0: next / lencode / lenbits for LENS and inflate_table(LENS) through the Section hypothesis ITC
     (itcall_ia; itc_at states it for a named result; at 1.4 the return address is ra = x1), to its return icl_LR
     with lrA: LMEMA for the state the call left (J6U's cd_S1), HP, MFRAMEA (the call's frame is MFRAMEA's), the
     registers and frame cells the walks after it read (left in frame 112, nlen's shadow address in frame 504, s6 =
     next's shadow address, s10 = ndist's).
   The arm's heap fact HP is a Section variable HPv with HPmf (HP across MFRAMEA0) and ITC.
   The 1.3.1 text was        's (          ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section End.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Variable HPv : (word -> option byte) -> Prop.
  Hypothesis HPmf : forall put0 put1 M M', HPv M -> MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v ->
                    HPv M'.
  Hypothesis ITC : itcall_ia v HPv RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  (* a cell across stores that miss it, down to its own store or an assumption *)
  Local Ltac wo :=
    repeat (apply cell_write_other; [| lia | zg | lia | rewrite ?length_Z_to_le_bytes'; zg
                                    | rewrite ?length_Z_to_le_bytes'; zg]);
    first [assumption | apply cell_write_same; [lia | zg]].

  (** a cell inside the frame, across a change that keeps the frame *)
  Lemma cell_frame : forall (M M' : word -> option byte) (a : Z) (n : nat) (y : Z),
    (forall x : word, FA <= bv_unsigned x < sp -> M' x = M x) -> FA <= a -> a + Z.of_nat n <= sp ->
    cell s6a_segs M a n y -> cell s6a_segs M' a n y.
  Proof using C.
    intros M M' a n y HK H1 H2 Hc. pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    apply (cell_agree_out s6a_segs [(0, FA); (sp, 2 ^ 64)] M M' a n y); [| | lia | lia | exact Hc].
    - intros x Hx. apply HK. pose proof (bv_unsigned_in_range _ x) as Hb.
      change (bv_modulus 64) with (2 ^ 64) in Hb. cbn [in_franges] in Hx. lia.
    - intros x Hx Hin. cbn [in_franges] in Hin. lia.
  Qed.

  (** ITC for a named result t (1.4: the return address is ra = x1) *)
  Lemma itc_at : forall (w : iw) (M : word -> option byte) (R : bvmap 5 word) (ty : codetype) (lo codes nx bits pb : Z)
                        (ra : word) (t : Z * arr * Z * Z * arr),
    t = inflate_table ty (is_lens (w_s w)) lo codes (is_codes (w_s w)) nx bits (is_work (w_s w)) ->
    LMEMA v w M -> HPv M -> 0 <= ir_put (w_r w) <= NO ->
    arr_len (is_lens (w_s w)) = 320 -> arr_len (is_codes (w_s w)) = 1444 -> arr_len (is_work (w_s w)) = 288 ->
    ARRB (is_lens (w_s w)) (is_work (w_s w)) (is_codes (w_s w)) ->
    getr R 2 = zw CSP -> getr R 4 = getr R0 4 ->
    getr R 10 = zw (Callee6i.cty6 ty) -> getr R 11 = zw (S + 168 + 2 * lo) -> getr R 12 = zw codes ->
    getr R 13 = zw (S + 160) -> getr R 14 = zw pb -> getr R 15 = zw (S + 808) -> getr R 1 = ra -> ret_ok ra ->
    (pb = S + 136 /\ is_lenbits (w_s w) = bits \/ pb = S + 140 /\ is_distbits (w_s w) = bits) ->
    is_next (w_s w) = nx ->
    0 <= lo -> lo + codes <= 320 -> 0 <= codes <= 288 ->
    (forall s, 0 <= s < codes -> arr_get (is_lens (w_s w)) (lo + s) <= 15) ->
    (ty = CODES -> codes <= 19 /\ bits = 7 /\ (forall s, 0 <= s < codes -> arr_get (is_lens (w_s w)) (lo + s) <= 7)) ->
    (ty = DISTS -> codes <= 32) ->
    (ty = LENS -> codes <= 286) ->   (*              , S4 YES         lext[29] is 71 at 1.4, the model keeps 203 *)
    1 <= bits <= 15 -> 0 <= nx -> nx + InftreesCoverage.it_room ty <= 1444 ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw AddrA.f_inflate_table) M s6a_rom) (mkst R' ra M' s6a_rom)
      /\ getr R' 10 = zw (Callee6i.it_ret t)
      /\ (Callee6i.it_ret t = 0 \/ Callee6i.it_ret t = 1 \/ Callee6i.it_ret t = -1)
      /\ (forall rg : reg, reg_in rg it_clob_ia = false -> getr R' rg = getr R rg)
      /\ LMEMA v (wset_s w (it_state (w_s w) (pb =? S + 136) t)) M'
      /\ HPv M'
      /\ (Callee6i.it_ret t = 0 ->
          1 <= Callee6i.it_bits t <= 15 /\ nx + 2 <= Callee6i.it_table t <= nx + InftreesCoverage.it_room ty)
      /\ arr_len (Callee6i.it_tbl t) = 1444 /\ arr_len (Callee6i.it_work t) = 288
      /\ ARRB (is_lens (w_s w)) (Callee6i.it_work t) (Callee6i.it_tbl t)
      /\ (forall x : word, M x <> None -> M' x <> None)
      /\ (forall x : word, FA <= bv_unsigned x < sp -> M' x = M x)
      /\ (forall x : word, ~ in_franges (ca_SCR v) (bv_unsigned x) -> ~ (CS <= bv_unsigned x < CSP)
            -> ~ (shadow_of CS <= bv_unsigned x < shadow_of CS + Z.of_nat (nshz CS IA_CSTK))
            -> ~ in_franges [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x)
         (* r2 (KEEP, g-residue): itcall_ia's keepA conjunct *)
         /\ (forall x : word, keepA v (bv_unsigned x)
               -> ~ in_franges [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x).
  Proof using ITC.
    intros w M R ty lo codes nx bits pb ra t Et. subst t. intros.
    (* driver world: the laid InflA_G4Sa.itcall_ia takes no `ty = LENS -> codes <= 286` premise; it is unused here *)
    apply (ITC w M R ty lo codes nx bits pb ra); assumption.
  Qed.

  (** at the return of one of the end's calls: the end's entry state s (the loop's end), the state s1 the call left;
      next is in frame 496 (LMEMA), s6 = next's shadow address, s10 = ndist's, frame 504 = nlen's *)
  Definition lrA (w0 : iw) (M0 : word -> option byte) (s s1 : inflate_state) (c : icall) (r : iregs)
             (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEMA v (mkW s1 c r) M /\ HPv M /\ MFRAMEA v (ir_put r) (ir_put r) M0 M
    /\ LXA v (mkW s c r) /\ RGA v (mkW s c r) /\ clkeep w0 (mkW s c r)
    /\ getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF) /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4
    /\ getr R 22 = zw ((S + 160) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw ((S + 152) / 2 ^ 3 + 2147450880)
    /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r)
    /\ cell s6a_segs M (FA + 112) 8 (ir_left r) /\ cell s6a_segs M (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880)
    /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ is_mode s = CODELENS /\ is_nlen s + is_ndist s <= is_have s /\ cdA s /\ ir_ret r = 0.

  (** from the dispatch head to BAD's arm, with HP *)
  Lemma bad_head : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    LMEMA v w M -> LXA v w -> LFIXA v R -> getr R 27 = zw (ir_have (w_r w)) -> getr R 20 = zw (ir_hold (w_r w)) ->
    getr R 19 = zw (ir_bits (w_r w)) -> getr R 29 = zw (ir_left (w_r w)) ->
    is_mode (w_s w) = BAD -> 0 <= ir_put (w_r w) <= NO -> 0 <= ir_next (w_r w) <= NI ->
    HPv M -> MFRAMEA v (ir_put (w_r w0)) (ir_put (w_r w)) M0 M -> same_blocksA (w_s w0) (w_s w) ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw pca_disp) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
      /\ arm_postA v w0 M0 (ARun tt w) R' M' (pca_arm BAD) /\ HPv M'.
  Proof using C FP HPmf.
    intros w0 M0 w R M HM HX HF G24 G26 G19 G30 Hm Hput Hnx HP MF SB.
    destruct (ia_head_entry0 v C RNG w R M FP HM HX HF G24 G26 G19 G30 ltac:(rewrite Hm; unfold HEAD, BAD, MEM; lia)
                Hput Hnx) as (R' & M' & MS & HE & MF0).
    rewrite Hm in MS. exists R', M'. split; [exact MS|].
    split; [cbn [arm_postA]; split; [rewrite Hm; reflexivity|]; split; [exact HE|];
            split; [exact SB | exact (mfA_trans v _ _ _ _ _ _ MF (MFRAMEA_of0 v _ _ _ _ MF0))]|].
    exact (HPmf _ _ _ _ HP MF0 ltac:(lia) ltac:(lia)).
  Qed.

  (** lens[256] = 0: "invalid code -- missing end-of-block" *)
  Lemma cle_noeob : forall (w0 : iw) (M0 : word -> option byte) (s : inflate_state) (c : icall) (r : iregs)
                           (R : bvmap 5 word) (M : word -> option byte),
    iclE v w0 M0 (mkW s c r) R M -> HPv M0 -> arr_get (is_lens s) 256 = 0 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_E) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
      /\ arm_postA v w0 M0 (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_code_missing_end_of_block) r))
                   R' M' (pca_arm BAD) /\ HPv M'.
  Proof using C FP HPmf.
    intros w0 M0 s c r R M HE HP0 H0.
    destruct HE as (HM & C488 & MF & HX & RG & KP & HF & G20 & G19 & G27 & C112 & G26 & G12 & C504 & Hm & CI & Hge).
    cbn [w_s w_c w_r] in *.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (isl_mode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as Cmode.
    cbn [iset_head is_mode wset_r w_s] in Cmode. rewrite Hm in Cmode. unfold CODELENS in Cmode.
    pose proof (ia_fs v _ M 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C456.
    pose proof (ia_fs v _ M 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ M 32 _ HM ltac:(unfold ia_fslots; ia_inl)) as C32.
    pose proof (ia_fs v _ M 224 _ HM ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ M 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C472. unfold BAD in C472.
    pose proof (la_lens _ _ _ HM 256 ltac:(lia)) as C256. cbn [wset_r w_s] in C256.
    replace (S + 168 + 2 * 256) with (S + 680) in C256 by lia. rewrite H0 in C256.
    assert (WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None)
      by (intros y Hy; apply (la_map_Z _ _ _ HM); lia).
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    pose proof HF as ((F2 & F8 & F9 & F18 & F25 & F23 & F20 & F3 & F4 & F1 & F31 & F10) & F30).
    assert (H30 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F30, ShadowSym.shadow_of_div; reflexivity).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof CI as (CnL & CnD & _).
    pose proof (icl_end_noeob M R FA S ZP (is_nlen s) (ir_left r) 0) as W. iaA_feedq W.
    destruct W as (R1 & MS1 & R1_29 & R1_28 & R1_7 & FR1).
    pose proof (lmemA_bad2 v C (mkW s c r) M MSG_invalid_code_missing_end_of_block AddrA.d_inflate____str__11 HM Rput
                  ltac:(right; vm_compute; left; reflexivity))
      as HM1.
    cbn [wset_s wset_c w_s w_c w_r] in HM1.
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & Xret & _).
    assert (HX1 : LXA v (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_code_missing_end_of_block) r)).
    { apply (LXA_chg v s c r _ _ r HX); try reflexivity.
      - rewrite Hm. unfold CODELENS, HEAD. lia.
      - rewrite Hm. unfold CODELENS, BAD. lia.
      - cbn [is_mode iset_mode]. unfold live_modeA, BAD, SYNC. lia.
      - cbn [is_mode iset_mode]. unfold bk_okA, BAD, LENEXT, DIST. split; intros X; discriminate X.
      - cbn [is_mode iset_mode]. unfold BAD, FLAGS. lia.
      - exact Xret.
      - cbn [ic_msg icset_msg]. unfold MSG_invalid_code_missing_end_of_block. lia. }
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M0
                    (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__11))
                            (zw (S + 8)) (Z_to_le_bytes 4 16209))).
    { apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_Z v C); [exact MF | lia | rewrite length_Z_to_le_bytes'; zg]. }
    destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
    assert (HF1 : LFIXA v R1) by (unfold LFIXA; iaA_keepr; repeat split; assumption).
    assert (B24 : getr R1 27 = zw (ir_have r)) by (iaA_keepr; exact G27).
    assert (B26 : getr R1 20 = zw (ir_hold r)) by (iaA_keepr; exact G20).
    assert (B19 : getr R1 19 = zw (ir_bits r)) by (iaA_keepr; exact G19).
    pose proof (HPmf _ _ _ _ HP0 MF1 ltac:(lia) ltac:(lia)) as HP1.
    assert (MFA : MFRAMEA v (ir_put (w_r w0)) (ir_put r) M0
                    (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__11))
                            (zw (S + 8)) (Z_to_le_bytes 4 16209)))
      by (rewrite <- K1; exact (MFRAMEA_of0 v _ _ _ _ MF1)).
    assert (SB1 : same_blocksA (w_s w0) (iset_mode s BAD))
      by (apply (sbA_trans _ s); [exact K6 | split; [reflexivity | split; reflexivity]]).
    destruct (bad_head w0 M0 (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_code_missing_end_of_block) r) R1 _ HM1 HX1
                HF1 B24 B26 B19 R1_29 eq_refl Rput ltac:(cbn [w_r]; lia) HP1 MFA SB1) as (R2 & M2 & MS2 & POST & HP2).
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|]. split; [exact POST | exact HP2].
  Qed.

  (** lens[256] <> 0: the LENS call, to its return *)
  Lemma cle_lens : forall (w0 : iw) (M0 : word -> option byte) (s : inflate_state) (c : icall) (r : iregs)
                          (R : bvmap 5 word) (M : word -> option byte),
    iclE v w0 M0 (mkW s c r) R M -> HPv M0 -> cdA s -> ir_ret r = 0 -> arr_get (is_lens s) 256 <> 0 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_E) M s6a_rom) (mkst R' (zw icl_LR) M' s6a_rom)
      /\ lrA w0 M0 s (cd_S1 s (cd_call1 s)) c r R' M'
      /\ getr R' 10 = zw (Callee6i.it_ret (cd_call1 s))
      /\ (Callee6i.it_ret (cd_call1 s) = 0 \/ Callee6i.it_ret (cd_call1 s) = 1 \/ Callee6i.it_ret (cd_call1 s) = -1)
      /\ (Callee6i.it_ret (cd_call1 s) = 0 -> 2 <= Callee6i.it_table (cd_call1 s) <= 852)
      /\ arr_len (Callee6i.it_tbl (cd_call1 s)) = 1444 /\ arr_len (Callee6i.it_work (cd_call1 s)) = 288
      /\ ARRB (is_lens s) (Callee6i.it_work (cd_call1 s)) (Callee6i.it_tbl (cd_call1 s)).
  Proof using C FP HPmf ITC.
    intros w0 M0 s c r R M HE HP0 HD Hret0 H256.
    destruct HE as (HM & C488 & MF & HX & RG & KP & HF & G20 & G19 & G27 & C112 & G26 & G12 & C504 & Hm & CI & Hge).
    cbn [w_s w_c w_r] in *.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (isl_mode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as Cmode.
    cbn [iset_head is_mode wset_r w_s] in Cmode. rewrite Hm in Cmode. unfold CODELENS in Cmode.
    pose proof (ia_fs v _ M 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C456.
    pose proof (ia_fs v _ M 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ M 32 _ HM ltac:(unfold ia_fslots; ia_inl)) as C32.
    pose proof (ia_fs v _ M 96 _ HM ltac:(unfold ia_fslots; ia_inl)) as C96.
    pose proof (ia_fs v _ M 80 _ HM ltac:(unfold ia_fslots; ia_inl)) as C80.
    pose proof (ia_fs v _ M 184 _ HM ltac:(unfold ia_fslots; ia_inl)) as C184.
    pose proof (ia_fs v _ M 176 _ HM ltac:(unfold ia_fslots; ia_inl)) as C176.
    pose proof (ia_fs v _ M 400 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    pose proof (ia_fs v _ M 88 _ HM ltac:(unfold ia_fslots; ia_inl)) as C88.
    pose proof (la_lens _ _ _ HM 256 ltac:(lia)) as C256. cbn [wset_r w_s] in C256.
    replace (S + 168 + 2 * 256) with (S + 680) in C256 by lia.
    assert (WS : forall y : word, S + 120 <= bv_unsigned y < S + 168 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    pose proof HF as ((F2 & F8 & F9 & F18 & F25 & F23 & F20 & F3 & F4 & F1 & F31 & F10) & F30).
    assert (H30 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F30, ShadowSym.shadow_of_div; reflexivity).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof HD as (QN & QD & QL & Alens & Awork & Acodes & AB).
    pose proof AB as (Bl & Bw & Bc).
    pose proof (Bl 256 ltac:(lia)) as B256. change (2 ^ 16) with 65536 in B256.
    pose proof (icl_end_lens M R FA S (is_nlen s) (ir_left r) (arr_get (is_lens s) 256)) as W.
    iaA_feedq W.
    destruct W as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_13 & R1_14 & R1_15 & R1_1 & R1_29 & R1_28 & R1_7 & R1_22 & R1_16
                   & FR1).
    (* LMEMA for the state LENS's call takes: next = 0, lencode = CDyn 0, lenbits = 9 *)
    pose proof (lmemA_upd_next v (mkW s c r) M 0 C HM Rput) as HMb. cbn [wset_s w_s w_c w_r] in HMb.
    replace (S + 1384 + 4 * 0) with (S + 1384) in HMb by lia.
    pose proof (lmemA_upd_lencode v _ _ (CDyn 0) C HMb Rput) as HMd. cbn [wset_s w_s w_c w_r codeptr_addr] in HMd.
    replace (S + 1384 + 4 * 0) with (S + 1384) in HMd by lia.
    pose proof (lmemA_upd_lenbits v _ _ 9 C HMd Rput) as HMe. cbn [wset_s w_s w_c w_r] in HMe.
    lazymatch type of MS1 with mstepsF _ _ _ (mkst _ _ ?Mx _) => set (M1 := Mx) in * end.
    set (sP := iset_lenbits (iset_lencode (iset_next s 0) (CDyn 0)) 9) in *.
    assert (HMP : LMEMA v (mkW sP c r) M1) by exact HMe.
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M0 M1).
    { unfold M1.
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [exact MF | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof (HPmf _ _ _ _ HP0 MF1 ltac:(lia) ltac:(lia)) as HP1.
    (* the call *)
    pose proof icl_LR_ok as RLR.
    assert (R1_11' : getr R1 11 = zw (S + 168 + 2 * 0)) by (rewrite R1_11; f_equal; lia).
    assert (Gpb : S + 136 = S + 136 /\ is_lenbits (w_s (mkW sP c r)) = 9
                  \/ S + 136 = S + 140 /\ is_distbits (w_s (mkW sP c r)) = 9) by (left; split; reflexivity).
    assert (Gnx : is_next (w_s (mkW sP c r)) = 0) by reflexivity.
    assert (GL15 : forall i, 0 <= i < is_nlen s -> arr_get (is_lens (w_s (mkW sP c r))) (0 + i) <= 15).
    { intros i Hi. rewrite Z.add_0_l. pose proof (QL i ltac:(lia)) as Q. exact (proj2 Q). }
    assert (GtyC : LENS = CODES -> is_nlen s <= 19 /\ 9 = 7
                   /\ (forall i, 0 <= i < is_nlen s -> arr_get (is_lens (w_s (mkW sP c r))) (0 + i) <= 7))
      by (intros X; discriminate X).
    assert (GtyD : LENS = DISTS -> is_nlen s <= 32) by (intros X; discriminate X).
    assert (GtyL : LENS = LENS -> is_nlen s <= 286) by (intros _; clear - QN; lia).
    assert (Groom : 0 + InftreesCoverage.it_room LENS <= 1444)
      by (cbn [InftreesCoverage.it_room]; unfold ENOUGH_LENS; lia).
    assert (Al' : arr_len (is_lens (w_s (mkW sP c r))) = 320) by exact Alens.
    assert (Lt' : arr_len (is_codes (w_s (mkW sP c r))) = 1444) by exact Acodes.
    assert (Lw' : arr_len (is_work (w_s (mkW sP c r))) = 288) by exact Awork.
    assert (AB' : ARRB (is_lens (w_s (mkW sP c r))) (is_work (w_s (mkW sP c r))) (is_codes (w_s (mkW sP c r))))
      by exact AB.
    assert (R1_2 : getr R1 2 = zw CSP) by (iaA_keepr; exact F2).
    assert (R1_4 : getr R1 4 = getr R0 4) by (iaA_keepr; exact F4).
    destruct (itc_at (mkW sP c r) M1 R1 LENS 0 (is_nlen s) 0 9 (S + 136) (zw icl_LR) (cd_call1 s) eq_refl HMP HP1 Rput
                Al' Lt' Lw' AB' R1_2 R1_4 R1_10 R1_11' R1_12 R1_13 R1_14 R1_15 R1_1 RLR Gpb Gnx ltac:(lia) ltac:(lia)
                ltac:(lia) GL15 GtyC GtyD GtyL ltac:(lia) ltac:(lia) Groom)
      as (R2 & M2 & MS2 & R2_10 & Hret & R2k & HM2 & HP2 & Hok & Lt & Lw & ABt & HG2 & HK2 & HE2 & HKA2).
    assert (HM2' : LMEMA v (mkW (cd_S1 s (cd_call1 s)) c r) M2).
    { rewrite <- it_state_S1. rewrite Z.eqb_refl in HM2. exact HM2. }
    (* the cells the walks after the call read *)
    assert (C112a : cell s6a_segs M1 (FA + 112) 8 (ir_left r)) by (unfold M1; wo).
    assert (C504a : cell s6a_segs M1 (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880)) by (unfold M1; wo).
    assert (C488a : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (unfold M1; wo).
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    split.
    - split; [exact HM2'|]. split; [exact HP2|].
      split; [exact (mfA_trans v _ _ _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF1)
                       (mfA_itc v (ir_put r) M1 M2 (S + 136) HG2 (conj HE2 HKA2) ltac:(lia) ltac:(lia)))|].
      split; [exact HX|]. split; [exact RG|]. split; [exact KP|].
      split; [iaA_keepr; exact F2|]. split; [iaA_keepr; exact F8|]. split; [iaA_keepr; exact F9|].
      split; [iaA_keepr; exact F18|]. split; [iaA_keepr; exact F25|]. split; [iaA_keepr; exact F23|].
      split; [iaA_keepr; exact F20|]. split; [iaA_keepr; exact F3|]. split; [iaA_keepr; exact F4|].
      split; [iaA_keepr; exact R1_22|]. split; [iaA_keepr; exact G26|]. split; [iaA_keepr; exact G27|].
      split; [iaA_keepr; exact G20|]. split; [iaA_keepr; exact G19|].
      split; [exact (cell_frame M1 M2 (FA + 112) 8 _ HK2 ltac:(lia) ltac:(zg) C112a)|].
      split; [exact (cell_frame M1 M2 (FA + 504) 8 _ HK2 ltac:(lia) ltac:(zg) C504a)|].
      split; [exact (cell_frame M1 M2 (FA + 488) 8 _ HK2 ltac:(lia) ltac:(zg) C488a)|].
      split; [exact Hm|]. split; [exact Hge|]. split; [exact HD | exact Hret0].
    - split; [exact R2_10|]. split; [exact Hret|].
      split; [intros E; destruct (Hok E) as (_ & T1 & T2); cbn [InftreesCoverage.it_room] in T2;
              unfold ENOUGH_LENS in T2; lia|].
      split; [exact Lt|]. split; [exact Lw | exact ABt].
  Qed.
End End.
End FXG.
