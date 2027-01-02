                                                                                                                   
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                                                                                                                               
                                                                                                                 
                                                                                                                     
                                                                              
                                                                                                                     
                                                                                                                  
                                                                
                                                                                                                  
                                                                                                                
                                                                
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Match2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Mt1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

                                                                       
Lemma not_shadowA : forall a n x Pb len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng a n -> a <= x < a + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng Pb len -> 0 < len ->
  x < Pb / 2 ^ 3 + 2147450880 \/ Pb / 2 ^ 3 + 2147450880 + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz Pb len) <= x.
Proof.
  intros a n x Pb len Ha Hx Hp Hl. unfold amem_rng, SHB, HIGHMEM_LO in *. unfold nshz.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

Section MLoop.
  Variables (P0 NO WB WN : Z) (win : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
  Hypothesis AmP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P0 NO.
  Hypothesis HP0 : 0 < P0.
  Hypothesis HNO : 0 < NO < 2 ^ 31.
  Hypothesis AmW : WN <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng WB WN.
  Hypothesis HWN : 0 <= WN.
  Hypothesis HWB : WN <> 0 -> 0 < WB.
  Hypothesis DWP : WN <> 0 -> WB + WN <= P0 \/ P0 + NO <= WB.
  Hypothesis Rp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P0 NO.
  Hypothesis Rps : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P0 / 2 ^ 3 + 2147450880) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P0 NO)).
  Hypothesis Rw : WN <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG WB WN.
  Hypothesis Rws : WN <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (WB / 2 ^ 3 + 2147450880) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz WB WN)).

  Definition faddrA (from : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fromptr) : Z := match from with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FWin i => WB + i | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut i => P0 + i end.
  Definition ffitsA (from : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fromptr) (cnt put : Z) : Prop :=
    match from with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FWin i => 0 <= i /\ i + cnt <= WN | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut i => 0 <= i /\ i < put end.

                                                                                    
  Record mlA (Mb : word -> option byte) (ob : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (put : Z) : Prop := MLAk {
    ml_len : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len ob = NO;
    ml_out : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb P0 1 1 put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ob);
    ml_obv : forall i, 0 <= i < NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ob i < 256;
    ml_win : WN <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb WB 1 1 WN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get win);
    ml_wv : forall i, 0 <= i < WN -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get win i < 256;
    ml_shp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb P0 NO;
    ml_shw : WN <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb WB WN;
    ml_wp : forall x : word, P0 <= bv_unsigned x < P0 + NO -> Mb x <> None }.

  Lemma mla_store : forall Mb ob put v, mlA Mb ob put -> 0 <= put < NO -> 0 <= v < 256 ->
    mlA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + put)) (Z_to_le_bytes 1 v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob put v) (put + 1).
  Proof.
    intros Mb ob put v [L O OV W WV SP SW WP] Hp Hv.
    assert (P47 : P0 + NO <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AmP; lia).
    assert (DA : agree_out [(P0 + put, 1)] Mb (wbytes Mb (zw (P0 + put)) (Z_to_le_bytes 1 v))).
    { eapply agree_out_wbytes; [apply agree_out_refl| lia| cbn; lia|].
      intros x Hx. cbn [in_franges]. left. cbn in Hx. lia. }
    constructor.
    - rewrite arr_len_set. exact L.
    - apply cells_snoc; [| lia |].
      + eapply cells_ext; [eapply cells_write_other; [exact O| cbn; lia| lia| lia| lia| cbn; lia| left; lia]|].
        intros i Hi. apply arr_get_set_other. lia.
      + rewrite arr_get_set_same by lia. replace (P0 + 1 * put) with (P0 + put) by lia.
        apply cell_write_same; lia.
    - intros i Hi. destruct (Z.eq_dec i put) as [->|Ne]; [rewrite arr_get_set_same by lia; exact Hv|].
      rewrite arr_get_set_other by lia. exact (OV i Hi).
    - intros HW0. specialize (W HW0). specialize (DWP HW0). pose proof (AmW HW0) as AW.
      assert (W47 : WB + WN <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AW; lia).
      eapply cells_write_other; [exact W| cbn; lia| specialize (HWB HW0); lia| lia| lia| cbn; lia| cbn; lia].
    - exact WV.
    - eapply shz_agree; [lia| lia| exact DA| | exact SP]. intros x Hx Hin.
      cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      pose proof (not_shadowA P0 NO (P0 + put) P0 NO AmP ltac:(lia) AmP ltac:(lia)) as X.
      rewrite shadow_of_div in Hx. unfold SHB in Hx. lia.
    - intros HW0. specialize (SW HW0). pose proof (AmW HW0) as AW.
      eapply shz_agree; [specialize (HWB HW0); lia| lia| exact DA| | exact SW]. intros x Hx Hin.
      cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      pose proof (not_shadowA P0 NO (P0 + put) WB WN AmP ltac:(lia) AW ltac:(lia)) as X.
      rewrite shadow_of_div in Hx. unfold SHB in Hx. lia.
    - intros x Hx. apply wbytes_grows. exact (WP x Hx).
  Qed.

                                                                                              
  Lemma mla_byte : forall Mb Pb len x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb Pb len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng Pb len -> 0 < Pb -> 0 < len ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG Pb len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Pb / 2 ^ 3 + 2147450880) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz Pb len)) -> Pb <= x < Pb + len ->
    (exists k, 0 <= k < 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.addr_ok x k
       /\ exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG x 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (x / 2 ^ 3 + 2147450880) 1.
  Proof.
    intros Mb Pb len x Z0 A0 HP Hl R0 Rs0 Hx.
    assert (P47 : Pb + len <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in A0; lia).
    split; [exact (sh_byte s6a_segs Mb Pb len x Z0 ltac:(lia) ltac:(lia) ltac:(lia) Hx)|].
    split; [eapply rng_sub; [exact R0| lia| lia]|].
    eapply rng_sub; [exact Rs0| |].
    - Z.div_mod_to_equations. lia.
    - unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
  Qed.

                                    
  Lemma iamt_loop : forall (k : nat) (Mb : word -> option byte) (Rb : bvmap 5 word) (ob : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (put : Z)
      (from : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.fromptr) (cnt : Z),
    Z.of_nat k = cnt -> 1 <= cnt ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (faddrA from) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (faddrA from) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + put) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + put) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cnt ->
    0 <= put -> put + cnt <= NO -> ffitsA from cnt put -> mlA Mb ob put ->
    forall ob' put' fr' c', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.match_copy win (ob, put, from, cnt) = (ob', put', fr', c') ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Mt1a.ia_MLOOP) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Mt1a.ia_MOUT) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ mlA M' ob' put' /\ put' = put + cnt /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + put')
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 10; 11; 12; 13; 14; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(P0 + put, cnt)] Mb M'
      /\ (forall x : word, Mb x <> None -> M' x <> None).
  Proof.
    induction k as [|k IH]; intros Mb Rb ob put from cnt Hk Hc G25 G12 G14 G11 G16 G13 Hp Hpc HF HM ob' put' fr' c' EMC;
      [lia|].
    pose proof HM as [L O OV W WV SP SW WP].
    assert (P47 : P0 + NO <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AmP; lia).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.InflA_Match1.match_copy_step win ob put from cnt) in EMC by lia.
    set (bv := match from with FWin i => arr_get win i | FOut i => arr_get ob i end) in EMC. cbv zeta in EMC.
                                                   
    assert (SRC : 0 < faddrA from < 2 ^ 47 /\ cell s6a_segs Mb (faddrA from) 1 bv /\ 0 <= bv < 256
                  /\ (exists kF, 0 <= kF < 8 /\ addr_ok (faddrA from) kF
                       /\ exists bs, rdn s6a_segs Mb (zw (faddrA from / 2 ^ 3 + 2147450880)) 1 = Some bs
                                     /\ bytes_le_to_Z bs = kF)
                  /\ rng RNG (faddrA from) 1 /\ rng RNG (faddrA from / 2 ^ 3 + 2147450880) 1).
    { destruct from as [i|i]; cbn [faddrA ffitsA] in HF |- *; subst bv.
      - assert (HW0 : WN <> 0) by lia. pose proof (AmW HW0) as AW. specialize (W HW0). specialize (SW HW0).
        pose proof (HWB HW0) as WB0.
        assert (W47 : WB + WN <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AW; lia).
        split; [lia|]. split; [replace (WB + i) with (WB + 1 * i) by lia; exact (W i ltac:(lia))|].
        split; [exact (WV i ltac:(lia))|].
        exact (mla_byte Mb WB WN (WB + i) SW AW WB0 ltac:(lia) (Rw HW0) (Rws HW0) ltac:(lia)).
      - split; [lia|]. split; [replace (P0 + i) with (P0 + 1 * i) by lia; exact (O i ltac:(lia))|].
        split; [exact (OV i ltac:(lia))|].
        exact (mla_byte Mb P0 NO (P0 + i) SP AmP HP0 ltac:(lia) Rp Rps ltac:(lia)). }
    destruct SRC as (FR & CF & BV & (kF & KF & OF & SF) & RF1 & RFs).
    destruct (mla_byte Mb P0 NO (P0 + put) SP AmP HP0 ltac:(lia) Rp Rps ltac:(lia))
      as ((kQ & KQ & OQ & SQ) & RQ1 & RQs).
    assert (WQ : forall x : word, P0 + put <= bv_unsigned x < P0 + put + 1 -> Mb x <> None)
      by (intros x Hx; apply WP; lia).
    assert (BV8 : 0 <= bv < 2 ^ 8) by lia.
    assert (HQ47 : 0 < P0 + put < 2 ^ 47) by lia.
    assert (Hn31 : 1 <= cnt < 2 ^ 31) by lia.
                                                                                                  
    edestruct (iamt_body Mb Rb (faddrA from) (P0 + put) cnt bv kF kQ RNG)
      as (R1 & MS1 & B14 & B12 & B11 & B16 & B10 & B13 & BF);
      try eassumption.
    set (M1 := wbytes Mb (zw (P0 + put)) (Z_to_le_bytes 1 bv)) in *.
    pose proof (mla_store Mb ob put bv HM ltac:(lia) BV) as HM1. fold M1 in HM1.
    assert (DA1 : agree_out [(P0 + put, 1)] Mb M1).
    { subst M1. eapply agree_out_wbytes; [apply agree_out_refl| lia| cbn; lia|].
      intros x Hx. cbn [in_franges]. left. cbn in Hx. lia. }
    assert (WM1 : forall x : word, Mb x <> None -> M1 x <> None) by (intros x Hx; subst M1; apply wbytes_grows; exact Hx).
    destruct (iamt_back M1 R1 (cnt - 1) RNG B13 ltac:(lia)) as (R2 & MS2 & B2).
    destruct (Z.eqb_spec cnt 1) as [E1|N1].
    - rewrite E1 in MS2. replace (1 - 1 =? 0) with true in MS2 by reflexivity. cbv iota in MS2.
      replace (cnt =? 1) with true in EMC by (symmetry; apply Z.eqb_eq; exact E1). cbv iota beta in EMC.
      injection EMC as <- <- <- <-.
      exists R2, M1. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split; [exact HM1|]. split; [lia|]. split; [rewrite B2, B10; f_equal; lia|].
      split; [intros q Hq; rewrite B2; apply BF; exact Hq|].
      split; [rewrite E1; exact DA1| exact WM1].
    - replace (cnt - 1 =? 0) with false in MS2 by (symmetry; apply Z.eqb_neq; lia). cbv iota in MS2.
      assert (HF1 : ffitsA (from_succ from) (cnt - 1) (put + 1))
        by (destruct from as [i|i]; cbn [ffitsA from_succ] in HF |- *; lia).
      specialize (IH M1 R2 (arr_set ob put bv) (put + 1) (from_succ from) (cnt - 1) ltac:(lia) ltac:(lia)
                    ltac:(rewrite B2, BF by reflexivity; exact G25)
                    ltac:(rewrite B2, B12; destruct from; cbn [faddrA from_succ]; f_equal; lia)
                    ltac:(rewrite B2, B14; destruct from; cbn [faddrA from_succ]; f_equal; lia)
                    ltac:(rewrite B2, B11; f_equal; lia) ltac:(rewrite B2, B16; f_equal; lia)
                    ltac:(rewrite B2, B13; reflexivity) ltac:(lia) ltac:(lia) HF1 HM1 ob' put' fr' c').
      replace (cnt =? 1) with false in EMC by (symmetry; apply Z.eqb_neq; exact N1). cbv iota beta in EMC.
      destruct (IH EMC) as (R' & M' & MS3 & HM' & Ep & B10' & BF' & DA' & WM').
      exists R', M'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      split; [exact HM'|]. split; [lia|]. split; [exact B10'|].
      split; [intros q Hq; rewrite BF', B2 by exact Hq; apply BF; exact Hq|].
      split; [| intros x Hx; apply WM', WM1, Hx].
      eapply agree_out_trans.
      + eapply agree_out_weaken; [exact DA1|]. intros x Hx. cbn [in_franges] in Hx |- *. left. lia.
      + eapply agree_out_weaken; [exact DA'|]. intros x Hx. cbn [in_franges] in Hx |- *. left. lia.
  Qed.
End MLoop.
End FXG.
