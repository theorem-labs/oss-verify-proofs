(*      SPEED EDITION (           ,           , proof only, statements SAME): blk_NS2b's premises one per sentence, one narrow slia fast path; zify flag line #[local] (           ) *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's main loop (            +0x630): one trip is the model's it_step
   (I6S/S_It0.it_step_eq: ItBreak tr_st1 at +0x9e4, ItCont tr_st1 back at +0x630, ItFail tr_st2 at +0xab8 with a0 = 1,
   ItCont tr_st3 back at +0x630 after a new sub-table); the loop is it_loop_n under it_loop_ok (it_safe). The loop
   invariant LI: the kept registers, the state's registers, ITMEM with count / table / the state's slots, drop is 0
   or root, low is the model's initial 4294967295 or below 2 ^ 15, next >= table. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import Rod6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.I6S Require S_It0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA It6a_1 It6a_7 It6a_8 It6a_9 It6a_10 It6a_11 It6a_12 It6a_13 It6a_14 It6a_15 It6a_16.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* the stock lia: I6S/S_It0 loads IK/ZTac, whose `Ltac lia ::= zlia_core` prunes contexts that the trip needs *)
Local Ltac slia := Zify.zify; xlia zchecker.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition it_pc (r : ItStep) : word :=
  match r with
  | ItCont _ => ((waddr! (AddrA.f_inflate_table + 0x684)) : word)
  | ItBreak _ => ((waddr! (AddrA.f_inflate_table + 0xa34)) : word)
  | ItFail _ => ((waddr! (AddrA.f_inflate_table + 0xac4)) : word)
  end.

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Hypothesis Hrod : rod6a_clear M0.
Hypothesis HrodW : forall x, ROD6a_LO <= x < ROD6a_HI -> ~ in_franges (ITW S pb F s1) x.
Hypothesis Hshlb : shz s6a_segs M0 LBASE_A 62.
Hypothesis Hshle : shz s6a_segs M0 LEXT_A 62.
Hypothesis Hshdb : shz0 s6a_segs M0 DBASE_A 64.
Hypothesis Hshde : shz0 s6a_segs M0 DEXT_A 64.
Hypothesis Hroot : 1 <= root <= 15.
Hypothesis Hmx : 1 <= mx <= 15.
Hypothesis Hnx : 0 <= nx < 1444.
(* zlib 1.4 (                 ): CODES stores 0 for base / extra, so the walk needs work[sym] < match there; the
   fact is carried by an abstract invariant of the model's loop (instantiated in It6a_26) *)
Variable PI : ItSt -> Prop.
Hypothesis PIw : forall st, PI st -> ty = CODES -> arr_get (t_work st) (t_sym st) < it_match ty.
Hypothesis PIs : forall st st', PI st -> it_step (itm_ctx ty lens lo nx root mx) st = ItCont st' -> PI st'.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (shl32 1 (t_curr st))).
Local Notation NXT := (S + 1384 + 4 * nx).
Local Notation X := (itm_ctx ty lens lo nx root mx).
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

(** the loop invariant at +0x630, the break state at +0x9e4, the failure at +0xab8 *)
Definition LI (st : ItSt) (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  KM regs /\ MSR S st regs /\ MTR ty regs /\ IM65 m (t_count st) (t_work st) (t_tbl st) NXT bt (SVm st)
  /\ (t_drop st = 0 \/ t_drop st = root) /\ (t_low st = 4294967295 \/ 0 <= t_low st < 2 ^ 15) /\ nx <= t_next st.
Definition BRK (st : ItSt) (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  KM regs /\ MSR S st regs /\ getr regs 6 = zw (t_len st - t_drop st)
  /\ IM65 m (t_count st) (t_work st) (t_tbl st) NXT bt (SVm st) /\ nx <= t_next st
  /\ 0 <= t_drop st <= t_len st /\ t_len st <= 15 /\ 0 <= t_huff st < 65536 /\ 0 <= t_used st < 65536.
Definition FAIL(st : ItSt) (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  KM regs /\ getr regs 10 = zw 1 /\ exists SV, IM65 m (t_count st) (t_work st) (t_tbl st) NXT bt SV /\ SVin SV.
Definition it_post (r : ItStep) (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  match r with ItCont st' => LI st' regs m | ItBreak st' => BRK st' regs m | ItFail st' => FAIL st' regs m end.

Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.
Local Ltac keep2 Hf2 Hf1 H := match goal with |- getr ?R ?k = _ => rewrite (Hf2 k), (Hf1 k) by reflexivity; exact H end.

(** one trip of the main loop *)
Lemma trip : forall st regs m,
  LI st regs m -> (ty = CODES -> arr_get (t_work st) (t_sym st) < it_match ty) ->
  it_trip_ok X 288 320 1444 st = true ->
  (forall st', it_step X st = ItCont st' -> it_trip_ok X 288 320 1444 st' = true) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x684)) : word) m s6a_rom)
                               (mkst R (it_pc (it_step X st)) m' s6a_rom)
   /\ it_post (it_step X st) R m'.
Proof.
  fpi_facts FPI.
  intros st regs m (HK & HSt & HT & HM & Hdr & Hlow & Hnxn) HcB Hok Hok'.
  destruct (S_It0.trip_ok_facts _ _ _ _ _ Hok)
    as (Hsym & Hlen & Hdrop & Hcurr & Hhuff & Hnext & Hused & _ & _ & _ & Hfit & Hnl & Hnew).
  cbn [x_max x_lens x_lens_ofs x_ty x_table x_root itm_ctx] in Hnl, Hnew.
  destruct (trip_A B Hrod HrodW Hshlb Hshle Hshdb Hshde st regs m HK HSt HT HM Hok HcB)
    as (R5 & m3 & Hms5 & HM3 & HK5 & HS5 & A11 & A7 & A28).
  assert (Pl : 1 <= 2 ^ (t_len st - 1) <= 2 ^ 14) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; slia).
  assert (Hi2 : 0 <= S_It0.tr_incr2 st < 2 ^ 15).
  { unfold S_It0.tr_incr2. rewrite S_It0.it_incr_back_eq, S_It0.shl32_1 by slia.
    pose proof (S_It0.incr_range (t_huff st) 32 (2 ^ (t_len st - 1)) ltac:(slia)). slia. }
  destruct (blk_CT B st R5 m3 (S_It0.tr_tbl1 X st) HK5 HS5 HM3 A11 Hi2 ltac:(slia) Hlen Hhuff Hmx
              ltac:(intros Hc Hl; destruct (Hnl Hc Hl) as (N1 & _ & N3 & _); split; [exact N1 | exact N3]))
    as (R6 & m4 & Hms6 & HM4 & HK6 & B31 & B24 & B5 & B30 & B15 & B29 & Hfr6). unfold MTR in B29, HT.
  assert (B7 : getr R6 6 = zw (t_len st - t_drop st)) by keep Hfr6 A7.
  assert (B28 : getr R6 25 = zw 1) by keep Hfr6 A28.
  rewrite S_It0.it_step_eq.
  destruct (S_It0.tr_brk X st) eqn:Ebrk.
  - (* ItBreak tr_st1 at +0x9e4 *)
    exists R6, m4. split; [eapply mstepsF_trans; [exact Hms5 | exact Hms6]|].
    cbn [it_post]. unfold BRK, MSR. cbn [t_sym t_drop t_huff t_len t_next t_count t_tbl t_work t_used t_low t_curr S_It0.tr_st1].
    assert (El : S_It0.tr_len X st = t_len st).
    { unfold S_It0.tr_brk in Ebrk. unfold S_It0.tr_len. apply andb_prop in Ebrk as (E1 & E2). rewrite E1, E2. reflexivity. }
    split; [exact HK6|]. split.
    { split; [unfold S_It0.tr_sym; rewrite S_It0.wrap32_small by slia; exact B31|]. tauto. }
    split; [rewrite El; exact B7|]. split; [exact HM4|]. split; [exact Hnxn|]. rewrite El.
    split; [slia|]. split; [slia|]. split; [|slia].
    unfold S_It0.tr_huff. destruct (Z.eqb_spec (S_It0.tr_incr2 st) 0); cbn [negb]; [slia|].
    pose proof (S_It0.land_le_r (t_huff st) (S_It0.tr_incr2 st - 1) ltac:(slia) ltac:(slia)).
    pose proof (Z.land_nonneg (t_huff st) (S_It0.tr_incr2 st - 1)) as [_ LN]. specialize (LN (or_introl (proj1 Hhuff))).
    slia.
  - (* the sub-table test at +0x818 *)
    assert (Hlen' : 1 <= S_It0.tr_len X st <= 15).
    { unfold S_It0.tr_len. cbn [x_max x_lens x_lens_ofs itm_ctx].
      destruct (Z.eqb_spec (S_It0.tr_c st) 0) as [Ec|Ec]; [destruct (Z.eqb_spec (t_len st) mx) as [Em|Em]|]; cbn [andb negb];
        try slia. unfold S_It0.tr_sym. rewrite S_It0.wrap32_small by slia. destruct (Hnl Ec Em) as (_ & _ & _ & N4). slia. }
    assert (Hh' : 0 <= S_It0.tr_huff st < 2 ^ 16).
    { unfold S_It0.tr_huff. destruct (Z.eqb_spec (S_It0.tr_incr2 st) 0); cbn [negb]; [slia|].
      pose proof (S_It0.land_le_r (t_huff st) (S_It0.tr_incr2 st - 1) ltac:(slia) ltac:(slia)).
      pose proof (Z.land_nonneg (t_huff st) (S_It0.tr_incr2 st - 1)) as [_ LN]. specialize (LN (or_introl (proj1 Hhuff))). slia. }
    destruct (blk_SBC B st R6 m4 (S_It0.tr_count st) (S_It0.tr_tbl1 X st) (S_It0.tr_huff st) (S_It0.tr_len X st)
                HK6 B24 B15 HM4 Hh' ltac:(slia) Hroot ltac:(slia))
      as (R7 & Hms7 & C7 & Hfr7).
    assert (Esub : ((root <? S_It0.tr_len X st) && negb (Z.land (S_It0.tr_huff st) (2 ^ root - 1) =? t_low st))
                   = S_It0.tr_sub X st).
    { unfold S_It0.tr_sub. cbn [x_root x_mask itm_ctx]. unfold itm_used. rewrite S_It0.shl32_1 by slia. reflexivity. }
    rewrite Esub in Hms7.
    destruct (S_It0.tr_sub X st) eqn:Esb; pose proof Esb as Esb0.
    2:{ (* ItCont tr_st1 *)
      exists R7, m4. split; [eapply mstepsF_trans; [exact Hms5 | eapply mstepsF_trans; [exact Hms6 | exact Hms7]]|].
      cbn [it_post]. unfold LI, MSR.
      cbn [t_sym t_drop t_huff t_len t_next t_count t_tbl t_work t_used t_low t_curr S_It0.tr_st1].
      split; [eapply KMb_frame; [| exact HK6 | exact Hfr7]; reflexivity|].
      split.
      { split; [unfold S_It0.tr_sym; rewrite S_It0.wrap32_small by slia; keep Hfr7 B31|].
        split; [keep Hfr7 B5|]. split; [keep Hfr7 B24|]. split; [keep Hfr7 B15 | keep Hfr7 B30]. }
      split; [unfold MTR; keep Hfr7 B29|].
      split; [exact HM4|]. tauto. }
    (* a new sub-table at +0x890 *)
    unfold S_It0.tr_sub in Esb. cbn [x_root x_mask itm_ctx] in Esb. apply andb_prop in Esb as (Er & _). apply Z.ltb_lt in Er.
    assert (Etd : S_It0.tr_drop X st = root).
    { unfold S_It0.tr_drop. cbn [x_root itm_ctx]. destruct Hdr as [-> | ->]; [reflexivity|].
      destruct (Z.eqb_spec root 0); [slia | reflexivity]. }
    set (len' := S_It0.tr_len X st) in *.
    assert (Ecurr : S_It0.tr_curr X st
                    = fst (loopZ 16 (S_It0.curr_body (S_It0.tr_count st) root mx) (len' - root, 2 ^ (len' - root)))).
    { unfold S_It0.tr_curr. rewrite Etd, S_It0.it_subtable_curr_eq. cbn [x_max itm_ctx]. fold len'.
      rewrite S_It0.wrap32_small by slia. rewrite Z.shiftl_1_l.
      assert (1 <= 2 ^ (len' - root) <= 2 ^ 14) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; slia).
      rewrite swrap32_id by slia. reflexivity. }
    destruct (S_It0.curr_result_range (S_It0.tr_count st) root mx 16 (len' - root) (2 ^ (len' - root))
                ltac:(slia) ltac:(slia) ltac:(slia) ltac:(slia) ltac:(slia)) as (CR1 & CR2 & CR3).
    rewrite <- Ecurr in CR1, CR2, CR3. set (cu := S_It0.tr_curr X st) in *.
    assert (C7' : getr R7 6 = zw (S_It0.tr_low X st)).
    { rewrite (C7 Er). unfold S_It0.tr_low. cbn [x_mask itm_ctx]. unfold itm_used. rewrite S_It0.shl32_1 by slia.
      reflexivity. }
    destruct (blk_NS0 B R7 m4 (t_drop st) len' ltac:(eapply KMb_frame; [| exact HK6 | exact Hfr7]; reflexivity)
                ltac:(keep Hfr7 B5) ltac:(keep Hfr7 B15) ltac:(keep Hfr7 B28) Hdr ltac:(slia) ltac:(slia) Hmx)
      as (R8 & Hms8 & HK8 & D29 & D11 & D6 & D5 & Hfr8).
    (* both paths reach +0x904 with a1 = 1 << curr, t1 = curr *)
    assert (H904 : exists R10, mstepsF s6a_segs RNG (mkst R8 (if len' <? mx then ((waddr! (AddrA.f_inflate_table + 0x904)) : word)
                                                       else ((waddr! (AddrA.f_inflate_table + 0x954)) : word)) m4 s6a_rom)
                                          (mkst R10 ((waddr! (AddrA.f_inflate_table + 0x954)) : word) m4 s6a_rom)
                   /\ KM R10 /\ getr R10 11 = zw (2 ^ cu) /\ getr R10 7 = zw cu /\ getr R10 1 = zw root
                   /\ getr R10 25 = zw 1
                   /\ (forall r, reg_in r [7; 10; 11; 16; 17; 28]%bv = false -> getr R10 r = getr R8 r)).
    { destruct (Z.ltb_spec len' mx) as [Elt|Ege].
      - assert (Pl' : 1 <= 2 ^ (len' - root)) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; slia).
        destruct (nsl_loop B (root:=root) (mx:=mx) (bt:=bt) (Z.to_nat (mx - len' - 1)) R8 m4 (S_It0.tr_count st) (t_work st) (S_It0.tr_tbl1 X st) NXT
                    (SVm st) len' (2 ^ (len' - root)) 16 ltac:(rewrite Z2Nat.id by slia; slia)
                    ltac:(rewrite Z2Nat.id by slia; slia) HK8 HM4 (D5 Elt) D11 D29 D6 ltac:(slia) Er ltac:(slia) ltac:(slia))
          as (R9 & Hms9 & HK9 & E29 & E6 & Hfr9).
        rewrite <- Ecurr in E6. fold cu in E6.
        destruct (blk_NS1 B R9 m4 cu E6 ltac:(rewrite (Hfr9 25%bv), (Hfr8 25%bv) by reflexivity; keep Hfr7 B28) ltac:(slia)) as (R10 & Hms10 & F11 & F28 & Hfr10).
        exists R10. split; [eapply mstepsF_trans; [exact Hms9 | exact Hms10]|].
        split; [eapply KMb_frame; [| exact HK9 | exact Hfr10]; reflexivity|].
        split; [exact F11|]. split; [keep Hfr10 E6|]. split; [keep Hfr10 E29|]. split; [exact F28|].
        intros r Hr'. rewrite (Hfr10 r ltac:(eapply reg_in_sub; [| exact Hr']; reflexivity)).
        apply Hfr9. exact Hr'.
      - assert (Ec : cu = len' - root) by (apply CR3; slia).
        exists R8. split; [apply mstepsF_refl|]. split; [exact HK8|].
        split; [rewrite Ec; exact D11|]. split; [rewrite Ec; exact D6|]. split; [exact D29|].
        split; [rewrite (Hfr8 25%bv) by reflexivity; keep Hfr7 B28|]. intros r _; reflexivity. }
    destruct H904 as (R10 & Hms10 & HK10 & G11 & G6 & G29 & G28 & Hfr10).
    assert (Hcu : 1 <= cu <= 14) by slia.
    destruct (blk_NS2a B st R10 m4 (S_It0.tr_count st) (S_It0.tr_tbl1 X st) cu HK10 HM4 G11 ltac:(slia) Hused)
      as (R11 & Hms11 & HK11 & H10 & H17 & Hfr11).
    assert (Eused : S_It0.tr_used X st = t_used st + 2 ^ cu).
    { unfold S_It0.tr_used. fold cu. rewrite Z.shiftl_1_l.
      assert (2 ^ cu <= 2 ^ 14) by (apply Z.pow_le_mono_r; slia). rewrite S_It0.wrap32_small by slia. reflexivity. }
    cbn [x_ty itm_ctx]. rewrite Eused.
    destruct (it_not_enough ty (t_used st + 2 ^ cu)) eqn:Ene.
    + (* ItFail tr_st2 *)
      exists R11, m4. split.
      { eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|]. eapply mstepsF_trans; [exact Hms7|].
        eapply mstepsF_trans; [exact Hms8|]. eapply mstepsF_trans; [exact Hms10 | exact Hms11]. }
      cbn [it_post]. unfold FAIL. cbn [t_count t_tbl t_work S_It0.tr_st2].
      split; [exact HK11|]. split; [exact (H10 eq_refl)|]. exists (SVm st). split; [exact HM4 | apply SVin_b; reflexivity].
    + (* ItCont tr_st3 *)
      assert (Hst3 : it_step X st = ItCont (S_It0.tr_st3 X st)).
      { rewrite S_It0.it_step_eq, Ebrk, Esb0. cbn [x_ty itm_ctx]. rewrite Eused, Ene. reflexivity. }
      assert (Enx : S_It0.tr_next st = t_next st + 2 ^ t_curr st).
      { unfold S_It0.tr_next, S_It0.tr_fill. rewrite S_It0.shl32_1 by slia. reflexivity. }
      assert (Pc : 1 <= 2 ^ t_curr st <= 2 ^ 15) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; slia).
      pose proof (Hok' _ Hst3) as Hok3.
      destruct (S_It0.trip_ok_facts _ _ _ _ _ Hok3) as (_ & _ & _ & Hcurr3 & Hhuff3 & _ & _ & _ & _ & _ & Hfit3 & _ & _).
      cbn [t_next t_huff t_drop t_curr t_len S_It0.tr_st3] in Hcurr3, Hhuff3, Hfit3.
      rewrite Etd, Enx in Hfit3. rewrite Etd in Hcurr3. fold len' cu in Hcurr3, Hfit3. rewrite !Z.shiftl_1_l in Hfit3.
      assert (Hsh : 0 <= Z.shiftr (S_It0.tr_huff st) root) by (apply Z.shiftr_nonneg; slia).
      assert (Pm : 2 ^ (len' - root) <= 2 ^ cu) by (apply Z.pow_le_mono_r; slia).
      destruct (Hnew (S_It0.tr_st3 X st) Hst3) as (Hlo' & _ & _).
      { right. cbn [t_next S_It0.tr_st3]. rewrite Enx. slia. }
      cbn [t_low S_It0.tr_st3] in Hlo'.
      assert (Hlw : 0 <= S_It0.tr_low X st < 2 ^ 15).
      { unfold S_It0.tr_low. cbn [x_mask itm_ctx]. unfold itm_used. rewrite S_It0.shl32_1 by slia.
        assert (2 ^ root <= 2 ^ 15) by (apply Z.pow_le_mono_r; slia).
        pose proof (S_It0.land_le_r (S_It0.tr_huff st) (2 ^ root - 1) ltac:(slia) ltac:(slia)).
        pose proof (Z.land_nonneg (S_It0.tr_huff st) (2 ^ root - 1)) as [_ LN]. specialize (LN (or_introl (proj1 Hh'))). slia. }
      (*      SPEED EDITION (           , proof only): blk_NS2b's premises one per sentence (c8: the one sentence took
         6.8 s u); NsOR itself is cleared in each arithmetic premise proof *)
      pose proof (blk_NS2b B st R11 m4 (S_It0.tr_count st) (S_It0.tr_tbl1 X st) cu (S_It0.tr_low X st) (t_next st)
                  (t_used st + 2 ^ cu) HK11 HM4 H17 ltac:(keep Hfr11 G6) ltac:(keep Hfr11 G29)
                  ltac:(rewrite (Hfr11 6%bv), (Hfr10 6%bv), (Hfr8 6%bv) by reflexivity; exact C7')
                  ltac:(keep Hfr11 G28)
                  ltac:(rewrite (Hfr11 30%bv), (Hfr10 30%bv), (Hfr8 30%bv), (Hfr7 30%bv) by reflexivity; exact B30)) as NsOR.
      assert (NsP14 : 2 ^ cu <= 2 ^ 14) by (clear NsOR; apply Z.pow_le_mono_r; slia).
      (* fast path: 0 <= used' < 2 ^ 17 from t_used's bound and 2 ^ cu <= 2 ^ 14 alone; the whole-context slia last *)
      specialize (NsOR ltac:(clear NsOR; first [ solve [ clear - Hused NsP14 Hcu;
                                                         assert (0 < 2 ^ cu) by (apply Z.pow_pos_nonneg; lia); slia ]
                                                | slia ]) Hcu Hlw).
      specialize (NsOR ltac:(clear NsOR; slia) Hroot).
      specialize (NsOR ltac:(clear NsOR; slia)).
      specialize (NsOR ltac:(clear NsOR; slia)).
      specialize (NsOR ltac:(clear NsOR; slia)).
      specialize (NsOR ltac:(clear NsOR; slia)).
      destruct NsOR as (R12 & m5 & Hms12 & HM5 & HK12 & J5 & J30 & Hfr12).
      exists R12, m5. split.
      { eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|]. eapply mstepsF_trans; [exact Hms7|].
        eapply mstepsF_trans; [exact Hms8|]. eapply mstepsF_trans; [exact Hms10|].
        eapply mstepsF_trans; [exact Hms11 | exact Hms12]. }
      cbn [it_post]. unfold LI, MSR.
      cbn [t_sym t_drop t_huff t_len t_next t_count t_tbl t_work t_used t_low t_curr S_It0.tr_st3].
      split; [exact HK12|].
      split.
      { split; [unfold S_It0.tr_sym; rewrite S_It0.wrap32_small by slia;
                rewrite (Hfr12 31%bv), (Hfr11 31%bv), (Hfr10 31%bv), (Hfr8 31%bv), (Hfr7 31%bv) by reflexivity; exact B31|].
        split; [rewrite Etd; exact J5|].
        split; [rewrite (Hfr12 24%bv), (Hfr11 24%bv), (Hfr10 24%bv), (Hfr8 24%bv), (Hfr7 24%bv) by reflexivity; exact B24|].
        split; [rewrite (Hfr12 15%bv), (Hfr11 15%bv), (Hfr10 15%bv), (Hfr8 15%bv), (Hfr7 15%bv) by reflexivity; exact B15|].
        rewrite Enx. exact J30. }
      split.
      { unfold MTR. rewrite (Hfr12 29%bv), (Hfr11 29%bv), (Hfr10 29%bv), (Hfr8 29%bv), (Hfr7 29%bv) by reflexivity.
        exact B29. }
      split.
      { unfold S_It0.tr_tbl2. cbn [x_table x_root itm_ctx]. rewrite Enx, Eused, lowv_small by slia.
        fold cu. rewrite (S_It0.shl32_1 cu) by slia. exact HM5. }
      split; [right; exact Etd|]. split; [right; exact Hlw|]. rewrite Enx. slia.
Qed.

(** the main loop: it_loop_n under it_loop_ok *)
Lemma main_loop : forall k st regs m,
  LI st regs m -> PI st -> it_loop_ok k X 288 320 1444 st = true ->
  exists R m', match it_loop_n X (Z.of_nat k) st with
               | inl st' => mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x684)) : word) m s6a_rom)
                                            (mkst R ((waddr! (AddrA.f_inflate_table + 0xa34)) : word) m' s6a_rom)
                            /\ BRK st' R m' /\ (t_huff st' <> 0 -> 0 <= t_next st' + t_huff st' < 1444)
               | inr st' => mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x684)) : word) m s6a_rom)
                                            (mkst R ((waddr! (AddrA.f_inflate_table + 0xac4)) : word) m' s6a_rom)
                            /\ FAIL st' R m'
               end.
Proof.
  fpi_facts FPI.
  induction k as [|k IH]; intros st regs m HL HP Hok; [cbn [it_loop_ok] in Hok; discriminate|].
  rewrite it_loop_ok_S in Hok. apply andb_prop in Hok as (Htrip & Hrest).
  destruct (trip st regs m HL (PIw st HP) Htrip) as (R1 & m1 & Hms1 & Hpost).
  { intros st' Hs. rewrite Hs in Hrest. destruct k as [|k']; [cbn [it_loop_ok] in Hrest; discriminate|].
    rewrite it_loop_ok_S in Hrest. apply andb_prop in Hrest as (H1 & _). exact H1. }
  rewrite it_loop_n_step by slia.
  destruct (it_step X st) as [st'|st'|st'] eqn:Es; cbn [it_pc it_post] in Hms1, Hpost.
  - destruct (IH st' R1 m1 Hpost (PIs st st' HP Es) Hrest) as (R2 & m2 & HR2).
    exists R2, m2. replace (Z.of_nat (Datatypes.S k) - 1) with (Z.of_nat k) by slia.
    destruct (it_loop_n X (Z.of_nat k) st') as [s|s].
    + destruct HR2 as (Hms2 & Hb & Hh). split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. tauto.
    + destruct HR2 as (Hms2 & Hf). split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2] | exact Hf].
  - exists R1, m1. split; [exact Hms1|]. split; [exact Hpost|].
    intros Hh. destruct (Z.eqb_spec (t_huff st') 0) as [E|E]; [slia|]. cbn [negb] in Hrest.
    apply andb_prop in Hrest as (A1 & A2). apply Z.leb_le in A1. apply Z.ltb_lt in A2. slia.
  - exists R1, m1. split; [exact Hms1 | exact Hpost].
Qed.
End Walk.
End FXG.
