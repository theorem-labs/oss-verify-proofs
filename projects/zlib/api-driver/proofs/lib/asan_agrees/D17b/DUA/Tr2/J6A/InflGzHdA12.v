(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA12.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): HEAD over the relation, part 5: the zlib header accepted
   (ihd_wok, ihd_ok_w0 / ihd_ok_wn: wbits := len when 0, dmax, flags), adler32(0, Z_NULL, 0) by        's
   D6A/AdlNullF6a contract (proved: D6A/CkNullPfA.adler32_null_run6aF_ok), then ihd_after (check := 1, strm->adler := 1,
   mode := DICTID / TYPE, INITBITS) to the dispatch. LMEMA across the call by InflA_StkA.lmemA_stk; the two check
   stores as g-residue's InflA_LvR2a.lv_T3A does them.
   zlib 1.4 (mmap-port           ): the accepted path's registers follow InflGzHdA5 / HdA6 at 1.4 (a0 = len - 8,
   s6 = left, the adler32 call links ra); the wbits = 0, len > 15 BAD exit moved to InflGzHdA11.hd_wbadP. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AdlNullF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkNullPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflA_Head3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Lv3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA11.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*                     lia with the context's disjunctions cleared first (plain lia as the fallback) *)
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].

(** wbits's store (ISLayout has no isl_upd_wbits: inflate() writes wbits only in the header) *)
Lemma isl_upd_wbitsA : forall segs LF DF mem S p s x,
  isl_scalars segs LF DF mem S p s -> 0 <= S -> S + isl_SIZE <= 2 ^ 64 ->
  isl_scalars segs LF DF (wbytes mem (zw (S + 68)) (Z_to_le_bytes 4 x)) S p (iset_wbits s x).
Proof.
  intros segs LF DF mem S p s x H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 10 68 4%nat x H eq_refl   (* zlib 1.4: wbits at S + 68 (1.3.1: 56) *)
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section P5.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Lemma lmemA_upd_wbitsA : forall (w : iw) (M : word -> option byte) (x : Z), LMEMA v w M ->
    0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_s w (iset_wbits (w_s w) x)) (wbytes M (zw (S + 68)) (Z_to_le_bytes 4 x)).
  Proof using C.
    intros w M x HM Hput. pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    apply (lmemA_sfield v w _ M _ _ C HM);
      [ left; cbn; lia
      | exact (isl_upd_wbitsA s6a_segs IA_LENFIX IA_DISTFIX M S (ISP ZP WB) (iset_head (w_s w) (ca_hd v)) x
                 (la_sc _ _ _ HM) ltac:(lia) ltac:(unfold isl_SIZE; lia))
      | reflexivity | reflexivity | reflexivity | reflexivity | exact Hput ].
  Qed.

  (** a callee in its own window [CSP - 8k, CSP) is one of MFRAMEA's *)
  Lemma mfA_stk : forall p M M' k, 0 < k < 2048 -> agree_out (StackA.stk_out CSP (8 * k)) M M' ->
    (forall x : word, M x <> None -> M' x <> None) -> MFRAMEA v p p M M'.
  Proof using C.
    intros p M M' k Hk AG GR.
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    unfold IA_CSTK, HIGHMEM_LO in *.
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    split; [lia|]. split; [exact GR|].
    intros x X1 X2 X3 X4 X5 X6 X7 X8. apply AG. intros Hin.
    pose proof (stkk_out_sub CSP k (bv_unsigned x) Hm8 ltac:(lia) Hk Hin) as H'.
    unfold StackA.stk_out in H'. cbn [in_franges] in H'. unfold IA_CSTK in X3, X4.
    destruct H' as [H'|[H'|[]]]; [apply X3; lia | apply X4; lia].
  Qed.

  (** the ok exit's state keeps LXA *)
  Lemma LXA_hok : forall s c r r' len mode, LXA v (mkW s c r) -> 0 < is_wrap s -> 8 <= len <= 15 ->
    (mode = TYPE \/ mode = DICTID) -> ir_in r' = ir_in r -> ir_ret r' = ir_ret r ->
    LXA v (mkW (iset_mode (iset_check (iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s len else s)
                                                             (2 ^ len)) 0) 1) mode)
               (icset_adler c 1) r').
  Proof.
    intros s c r r' len mode HX Hw Hl Hm Ei Er. unfold LXA in *.
    cbn [w_s w_c w_r] in *.
    destruct HX as (X1 & (X2a & X2b) & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
    destruct (Z.eqb_spec (is_wbits s) 0) as [Hz|Hz];
      cbn [iset_mode iset_check iset_flags iset_dmax iset_wbits icset_adler is_wrap is_wbits is_mode is_flags
           is_havedict is_back ic_msg].
    - split; [destruct X1 as [[A|(B & _)]|D]; [left; left; exact A | lia | right; exact D]|].
      split; [split; [right; lia | destruct X2b as [W|(W1 & _)]; [left; exact W | lia]]|].
      split; [destruct Hm as [-> | ->]; unfold live_modeA, TYPE, DICTID, SYNC; lia|].
      split; [left; reflexivity|].
      split; [rewrite Ei; exact X5|]. split; [rewrite Er; exact X6|]. split; [exact X7|]. split; [exact X8|].
      split; [destruct Hm as [-> | ->]; unfold bk_okA, TYPE, DICTID, LENEXT, DIST; split; intros E; discriminate E
             | destruct Hm as [-> | ->]; unfold TYPE, DICTID, FLAGS; intros E; discriminate E].
    - split; [destruct X1 as [[A|(B & _)]|D]; [left; left; exact A | lia | right; exact D]|].
      split; [split; [destruct X2a as [(W0 & _)|W]; [lia_nd | right; exact W] | exact X2b]|].
      split; [destruct Hm as [-> | ->]; unfold live_modeA, TYPE, DICTID, SYNC; lia|].
      split; [left; reflexivity|].
      split; [rewrite Ei; exact X5|]. split; [rewrite Er; exact X6|]. split; [exact X7|]. split; [exact X8|].
      split; [destruct Hm as [-> | ->]; unfold bk_okA, TYPE, DICTID, LENEXT, DIST; split; intros E; discriminate E
             | destruct Hm as [-> | ->]; unfold TYPE, DICTID, FLAGS; intros E; discriminate E].
  Qed.

  Local Ltac cwo := apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                             | rewrite length_Z_to_le_bytes'; cbn; lia].

  (** the check's two stores (check := 1, strm->adler := 1), as lv_T3A's *)
  Lemma lmemA_ck1 : forall s c r M, LMEMA v (mkW s c r) M -> 0 <= ir_put r <= NO ->
    LMEMA v (mkW (iset_check s 1) (icset_adler c 1) r) (lv_memK M ZP S 1).
  Proof using C.
    intros s c r M HM Hput.
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (lmemA_upd_check v (mkW s c r) M 1 C HM ltac:(cbn [w_r]; exact Hput)) as K1.
    cbn [wset_s w_s w_c w_r] in K1.
    set (MK := wbytes M (zw (S + 40)) (Z_to_le_bytes 8 1)) in K1.
    pose proof (icset_adler_fieldsA c 1) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    pose proof (la_zs _ _ _ K1) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
    cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
    assert (HZ : izsA v (lv_memK M ZP S 1) (icset_adler c 1)).
    { unfold izsA, lv_memK. fold MK. rewrite E1, E2, E3, E4, E7, E8, E9, E10, E11.
      split; [cwo; exact Y0|]. split; [cwo; exact Y8|]. split; [cwo; exact Y16|]. split; [cwo; exact Y24|].
      split; [cwo; exact Y32|]. split; [cwo; exact Y40|]. split; [exists ma; split; [cwo; exact Ym | exact Yok]|].
      split; [cwo; exact Y56|]. split; [cwo; exact Y64|]. split; [cwo; exact Y72|]. split; [cwo; exact Y80|].
      split; [apply cell_write_same; [lia | cbn; lia] | cwo; exact Y88]. }
    assert (HO : forall x : word, ~ (ZP <= bv_unsigned x < ZP + 112) -> lv_memK M ZP S 1 x = MK x).
    { intros x Hx. unfold lv_memK. fold MK. rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia).
      reflexivity. }
    pose proof (lmemA_zw v (mkW (iset_check s 1) c r) (icset_adler c 1) MK (lv_memK M ZP S 1) C K1 HO
                  ltac:(intros x Hx; unfold lv_memK; fold MK; apply wbytes_grows; exact Hx)
                  ltac:(cbn [w_r]; exact Hput) ltac:(cbn [w_c]; exact E5) ltac:(cbn [w_c]; exact E6) HZ) as K2.
    cbn [wset_c w_s w_r] in K2. exact K2.
  Qed.

  (** the header accepted: wbits := len when 0, dmax, flags, adler32's 1 into check and strm->adler, mode := DICTID
      when FDICT else TYPE, INITBITS *)
  (** the model's state after the accepted header *)
  Definition hd_okw (s : inflate_state) (c : icall) (r1 : iregs) : iw :=
    mkW (iset_mode (iset_check (iset_flags (iset_dmax
           (if is_wbits s =? 0 then iset_wbits s (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) else s)
           (2 ^ (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8))) 0) 1)
           (if negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0) then DICTID else TYPE))
        (icset_adler c 1)
        (irset_bits (irset_hold (irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4)) 0) 0).

  Lemma hd_okC : forall s c r r1 R M R1 R3 M1,
    ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 <> 0 ->
    InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31 = 0 -> ir_hold r1 mod 2 ^ 4 = 8 ->
    ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= 15 ->
    (is_wbits s = 0 \/ ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= is_wbits s) ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R3 (zw ihd_Z1) M1 s6a_rom) ->
    (forall q, reg_in q [11; 13]%bv = false -> getr R3 q = getr R1 q) ->
    LMEMA v (mkW s c r1) M1 -> hde v (is_wrap s) (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M', hd_pre v RNG (mkW s c r) (hd_okw s c r1) R M M1 R' M'.
  Proof using C FP.
    intros s c r r1 R M R1 R3 M1 HE Hw W1 Hd Hm Hl15 Hwk MS3 FR3 HM1 HH Ep Eo Er Ei El.
    destruct (hd_mpreC v RNG FP s c r1 R M R1 R3 M1 Hw W1 Hd MS3 FR3 HM1 HH) as (R4 & MS4 & FR4).
    unfold hd_okw.
    pose proof HE as (HM & HX & _).
    pose proof HX as (_ & (X2a & _) & _). cbn [w_s] in X2a.
    pose proof HH as (HF & G21 & G24 & G26 & G19 & G30 & G12 & G1 & RG & B16).
    cbn [w_r] in G21, G24, G26, G19, G30, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia_nd) ltac:(lia_nd)); lia_nd).
    assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
    pose proof (Z.mod_pos_bound (ir_hold r1 / 2 ^ 4) (2 ^ 4) ltac:(lia)) as Bm.
    set (len := ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) in *.
    assert (Hlen : 8 <= len <= 15) by (unfold len; lia_nd).
    pose proof (la_sh _ _ _ HM1) as (Zs & Zz & _).
    pose proof (isl_wbits s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM1)) as C56.
    cbn [is_wbits iset_head w_s] in C56.
    pose proof (ia_fs v _ _ 16 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C32.
    pose proof (ia_fs v _ _ 24 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C40.
    pose proof (ia_fs v _ _ 456 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C440.
    pose proof (la_map_S _ _ _ HM1) as MS. unfold mapped in MS.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    (* HNE-2 (pc-inflate, gzio = ivar_ref): the window check stores wbits := len first when it was 0 (ihd_wok0; else
       ihd_wok), to +0x3c48 (R5); then dmax, flags and the call (ihd_ok, R6). zlib 1.4 (mmap-port): the store comes
       after the size check (+0x3b50), to +0x3b64 with a0 = len - 8 and s6 = left; the call links ra *)
    assert (OKW : exists R5 R6 M2, mstepsF s6a_segs RNG (mkst R4 (zw ihd_M) M1 s6a_rom) (mkst R6 (zw ihd_ADL) M2 s6a_rom)
       /\ getr R5 22 = zw (ir_left r1) /\ (forall q, reg_in q [10; 11; 12; 13; 14; 22]%bv = false -> getr R5 q = getr R4 q)
       /\ getr R6 1 = zw (addr! (AddrA.f_inflate + 0x3bb4)) /\ getr R6 10 = zw 0 /\ getr R6 11 = zw 0
       /\ getr R6 12 = zw 0 /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R6 q = getr R5 q)
       /\ LMEMA v (mkW (iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s len else s) (2 ^ len)) 0) c r1) M2
       /\ MFRAMEA v (ir_put r) (ir_put r) M1 M2).
    { pose proof (Z.pow_le_mono_r 2 len 15 ltac:(lia) ltac:(lia)) as P15.
      pose proof (Z.pow_pos_nonneg 2 len ltac:(lia)) as P0'.
      destruct (Z.eqb_spec (is_wbits s) 0) as [Hw0|Hw0].
      - destruct (ihd_wok0 M1 R4 FA S ZP FK (ir_hold r1) (ir_left r1) ltac:(iaA_keepr; exact F9)
                    ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact G26) ltac:(iaA_keepr; exact G30)
                    HFA HFAa HS HSa HZ (ia_FK _ C) Hh64 ltac:(lia_nd) DS DZS DZF AmS AmZ Zs C40 RNG FpF FpS FpSs Hm
                    (is_wbits s) C56 ltac:(lia_nd) ltac:(intros y Hy; apply MS; lia) ltac:(lia_nd) Hw0)
          as (R5 & MS5 & B11 & B21 & FR5).
        pose proof (lmemA_upd_wbitsA (mkW s c r1) M1 len HM1 Hput1) as K1. cbn [wset_s w_s] in K1.
        pose proof (la_sh _ _ _ K1) as (Zs1 & _).
        pose proof (ia_fs v _ _ 16 _ K1 ltac:(unfold ia_fslots; ia_inl)) as C32'.
        pose proof (ia_fs v _ _ 456 _ K1 ltac:(unfold ia_fslots; ia_inl)) as C440'.
        pose proof (la_map_S _ _ _ K1) as MS1'. unfold mapped in MS1'.
        destruct (ihd_ok (wbytes M1 (zw (S + 68)) (Z_to_le_bytes 4 len)) R5 FA S len
                    ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25)
                    ltac:(rewrite B11; f_equal; unfold len; lia) HFA HS HSa Hlen DS AmS Zs1
                    C32' C440' ltac:(intros y Hy; apply MS1'; lia) RNG FpF FpS FpSs)
          as (R6 & MS6 & D1 & D10 & D11 & D12 & FR6).
        pose proof (lmemA_upd_dmax v _ _ (2 ^ len) C K1 Hput1) as K2. cbn [wset_s w_s] in K2.
        pose proof (lmemA_upd_flags v _ _ 0 C K2 Hput1) as K3. cbn [wset_s w_s] in K3.
        exists R5, R6. eexists. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6)|].
        split; [exact B21|]. split; [exact FR5|].
        split; [exact D1|]. split; [exact D10|]. split; [exact D11|]. split; [exact D12|]. split; [exact FR6|].
        split; [exact K3|].
        eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]].
        eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]].
        apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia].
      - assert (Hge : len <= is_wbits s) by (destruct Hwk as [Z0|G]; [contradiction | exact G]).
        destruct (ihd_wok M1 R4 FA S ZP FK (ir_hold r1) (ir_left r1) ltac:(iaA_keepr; exact F9)
                    ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact G26) ltac:(iaA_keepr; exact G30)
                    HFA HFAa HS HSa HZ (ia_FK _ C) Hh64 ltac:(lia_nd) DS DZS DZF AmS AmZ Zs C40 RNG FpF FpS FpSs Hm
                    (is_wbits s) C56 ltac:(lia_nd) ltac:(lia_nd) Hw0 ltac:(unfold len in Hge; lia_nd))
          as (R5 & MS5 & B11 & B21 & FR5).
        destruct (ihd_ok M1 R5 FA S len ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25)
                    ltac:(rewrite B11; f_equal; unfold len; lia) HFA HS HSa Hlen DS AmS Zs
                    C32 C440 ltac:(intros y Hy; apply MS; lia) RNG FpF FpS FpSs)
          as (R6 & MS6 & D1 & D10 & D11 & D12 & FR6).
        pose proof (lmemA_upd_dmax v (mkW s c r1) M1 (2 ^ len) C HM1 Hput1) as K2. cbn [wset_s w_s] in K2.
        pose proof (lmemA_upd_flags v _ _ 0 C K2 Hput1) as K3. cbn [wset_s w_s] in K3.
        exists R5, R6. eexists. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6)|].
        split; [exact B21|]. split; [exact FR5|].
        split; [exact D1|]. split; [exact D10|]. split; [exact D11|]. split; [exact D12|]. split; [exact FR6|].
        split; [exact K3|].
        eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]].
        apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]. }
    destruct OKW as (R5 & R6 & M2 & MS6 & B21 & FR5 & D1 & D10 & D11 & D12 & FR6 & HM2 & MF2).
    set (s3 := iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s len else s) (2 ^ len)) 0) in HM2.
    (* adler32(0, Z_NULL, 0) = 1 *)
    pose proof (la_sh _ _ _ HM2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk2).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    destruct (CkNullPfA.adler32_null_run6aF_ok RNG M2 R6 CSP (zw (addr! (AddrA.f_inflate + 0x3bb4)))
                ltac:(unfold ADLER_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                ltac:(intros x Hx; apply (la_map_cs _ _ _ HM2); unfold ADLER_FR6A, IA_CSTK in *; lia)
                (la_inv _ _ _ HM2) (proj1 (la_rt _ _ _ HM2))
                ltac:(unfold ADLER_FR6A; exact (proj2 (stkk_split M2 CSP 20 Hm8 H16 ltac:(lia) Stk2)))
                ltac:(apply ret_ok_even; reflexivity) D1
                ltac:(change (reg_get R6 2) with (getr R6 2); iaA_keepr; exact F2) D11 D12 Rimg
                ltac:(eapply rng_sub; [exact Rcs | unfold ADLER_FR6A, IA_CSTK in *; lia
                                      | unfold ADLER_FR6A, IA_CSTK in *; lia]))
      as (R7 & M3 & MS7 & A10 & A2 & FR7 & AG7 & GR7 & INV7 & STK7).
    pose proof (lmemA_stk v (mkW s3 c r1) M2 M3 20 C HM2 ltac:(lia) AG7 GR7 INV7 STK7 Hput1) as HM3.
    pose proof (mfA_stk (ir_put r) M2 M3 20 ltac:(lia) AG7 GR7) as MF3.
    (* check := 1, strm->adler := 1, mode, INITBITS, the dispatch *)
    pose proof (la_sh _ _ _ HM3) as (Zs3 & Zz3 & _).
    pose proof (ia_fs v _ _ 344 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C360.
    pose proof (ia_fs v _ _ 392 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C416.
    pose proof (ia_fs v _ _ 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C424.
    pose proof (ia_fs v _ _ 416 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C432.
    pose proof (ia_fs v _ _ 456 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C440'.
    pose proof (ia_fs v _ _ 448 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C456.
    rewrite (ShadowSym.shadow_of_div (S + 8)) in C456.
    pose proof (ia_fs v _ _ 464 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C472.
    pose proof (ia_fs v _ _ 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
    pose proof (la_map_Z _ _ _ HM3) as MZ3. unfold mapped in MZ3.
    set (mode := if negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0) then DICTID else TYPE).
    assert (Em : mode = (if Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0 then 16191 else 16189))
      by (unfold mode; destruct (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0); reflexivity).
    destruct (ihd_after M3 R7 FA S ZP FK (ir_hold r1) ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25)
                ltac:(change (getr R7 10) with (reg_get R7 10); exact A10) ltac:(iaA_keepr; exact G26)
                HFA HFAa HS HSa HZ HZa (ia_FK _ C) Hh64 DS DZS DZF AmS AmZ Zs3 Zz3
                C360 C416 C424 C432 C440' C456 C472 C480
                ltac:(intros y Hy; apply MS3'; lia) ltac:(intros y Hy; apply MZ3; lia) RNG FpF FpS FpSs FpZ FpZs
                mode Em)
      as (R8 & MS8 & E10 & E22 & E7 & E29 & E28 & E31 & E26 & E19 & E30 & FR8).
    (* the model side *)
    pose proof (lmemA_ck1 s3 c r1 M3 HM3 Hput1) as K2.
    pose proof (lmemA_upd_mode v (mkW (iset_check s3 1) (icset_adler c 1) r1) _ mode C K2 Hput1) as K3.
    cbn [wset_s w_s] in K3.
    set (r' := irset_bits (irset_hold (irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4)) 0) 0).
    pose proof (lmemA_rset v _ r' _ K3 eq_refl eq_refl eq_refl eq_refl) as K4. cbn [wset_r] in K4.
    pose proof (LXA_hok s c r r' len mode HX ltac:(lia) Hlen
                  ltac:(unfold mode; destruct (negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0)); [right | left]; reflexivity)
                  ltac:(unfold r'; cbn; exact Ei) ltac:(unfold r'; cbn; exact Er)) as HX4.
    exists R8, (wbytes (lv_memK M3 ZP S 1) (zw (S + 8)) (Z_to_le_bytes 4 mode)). unfold hd_pre.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS4
                    (mstepsF_trans s6a_segs RNG _ _ _ MS6 (mstepsF_trans s6a_segs RNG _ _ _ MS7 MS8)))|].
    split; [exact K4|]. split; [exact HX4|].
    split; [apply (LFIXA_rest v R1 R8 HF); first [assumption | (iaA_keepr; reflexivity)]|].
    split; [cbn [w_r]; unfold r'; cbn; iaA_keepr; exact G24|].
    split; [exact E26|]. split; [exact E19|].
    split; [cbn [w_r]; unfold r'; cbn; rewrite E30; iaA_keepr; exact B21|].
    split; [cbn [w_s is_mode iset_mode]; unfold mode; destruct (negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0));
            unfold HEAD, DICTID, TYPE, MEM; lia|].
    split; [cbn [w_r]; unfold r'; cbn; lia|].
    split; [cbn [w_r]; unfold r'; cbn; lia|].
    split; [unfold same_blocksA, s3; cbn [w_s];
            destruct (Z.eqb_spec (is_wbits s) 0) as [Hz|Hz];
            cbn [iset_mode iset_check iset_flags iset_dmax iset_wbits is_self_blk is_window_blk is_wbits];
            (split; [reflexivity|]); (split; [reflexivity|]); [rewrite Hz; lia | reflexivity]|].
    split; [cbn [w_r]; unfold r'; cbn; exact Ep|].
    cbn [w_r].
    eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]].
    unfold lv_memK.
    eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; right; lia]].
    eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]].
    eapply MFRAMEA_trans; [| exact MF3].
    exact MF2.
  Qed.

  (** the header accepted, no record *)
  Lemma hd_okP : forall s c r r1 R M R1,
    ca_hd v = 0 -> ENTRYA v (mkW s c r) R M -> 0 < is_wrap s < 8 -> Z.land (is_wrap s) 1 <> 0 ->
    InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31 = 0 -> ir_hold r1 mod 2 ^ 4 = 8 ->
    ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= 15 ->
    (is_wbits s = 0 \/ ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= is_wbits s) ->
    (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615) ->
    mstepsF s6a_segs RNG (mkst R (zw ihd_A) M s6a_rom) (mkst R1 (zw ihd_T) M s6a_rom) ->
    hde v (is_wrap s) (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm HEAD)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M
           (ARun tt (mkW (iset_mode (iset_check (iset_flags (iset_dmax
                            (if is_wbits s =? 0 then iset_wbits s (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) else s)
                            (2 ^ (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8))) 0) 1)
                            (if negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0) then DICTID else TYPE))
                         (icset_adler c 1)
                         (irset_bits (irset_hold (irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4)) 0)
                                     0)))
           R' M' pc'.
  Proof using C FP.
    intros s c r r1 R M R1 HD0 HE Hw W1 Hd Hm Hl15 Hwk Hng MS1 HH Ep Eo Er Ei El.
    destruct (hd_zpre v C RNG FP s c r r1 R M R1 HD0 HE Hw Hng MS1 HH Ep Eo Er) as (R3 & MS3 & FR3 & HM1).
    destruct (hd_okC s c r r1 R M R1 R3 _ HE Hw W1 Hd Hm Hl15 Hwk MS3
                ltac:(intros q Hq; apply FR3; eapply reg_in_sub; [| exact Hq]; reflexivity) HM1 HH Ep Eo Er Ei El)
      as (R' & M' & HP).
    apply (hd_pre_post v C RNG FP _ (hd_okw s c r1) R M _ R' M' HP).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & _).
    apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia].
  Qed.

  (* zlib 1.4 (mmap-port           ): the 1.3.1 text's LXA_hbadz, hd_badCz, hd_wbadzC and hd_wbadzP (the BAD exit
     with wbits = 0 and len > 15, after gzio's store wbits := len) are gone: at 1.4 that exit stores nothing and is
     InflGzHdA11.hd_wbadP's, which no longer asks wbits <> 0. *)
End P5.
End FXG.
