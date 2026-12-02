(* inflate_table, one trip of the main loop that opens a sub-table: the table pointer and the root entry, then
   the prelude of the next code; each side fact of the root-entry block in its own sentence. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Rod6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S Require S_It0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_11. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_14. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_15. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_16.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac slia := Zify.zify; xlia zchecker.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition it_pc (r : ItStep) : word :=
  match r with
  | ItCont _ => ((waddr! (AddrAU.f_inflate_table + 0x74c)) : word)
  | ItBreak _ => ((waddr! (AddrAU.f_inflate_table + 0xbf8)) : word)
  | ItFail _ => ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word)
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

Variable PI : ItSt -> Prop.
Hypothesis PIw : forall st, PI st -> ty = CODES -> arr_get (t_work st) (t_sym st) < it_match ty.
Hypothesis PIs : forall st st', PI st -> it_step (itm_ctx ty lens lo nx root mx) st = ItCont st' -> PI st'.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st)).

Local Notation SVt st := ((64, 8%nat, (t_len st - t_drop st) * 256) :: SVm st).
Local Notation NXT := (S + 1384 + 4 * nx).
Local Notation X := (itm_ctx ty lens lo nx root mx).

Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Definition LI (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.ItSt) (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  KM regs /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.MSR S st regs /\ IM65 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_tbl st) NXT bt (SVm st)
  /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st = root) /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_low st = 4294967295 \/ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_low st < 2 ^ 15) /\ nx <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st.
Definition BRK (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.ItSt) (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  KM regs /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_10.MSRk S st regs
  /\ IM65 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_tbl st) NXT bt (SVt st) /\ nx <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st
  /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st <= 15 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_huff st < 65536 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_used st < 65536.
Definition FAIL(st : ItSt) (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  KM regs /\ getr regs 10 = zw 1 /\ exists SV, IM65 m (t_count st) (t_work st) (t_tbl st) NXT bt SV /\ SVin SV.
Definition it_post (r : ItStep) (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  match r with ItCont st' => LI st' regs m | ItBreak st' => BRK st' regs m | ItFail st' => FAIL st' regs m end.

Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.
Local Ltac keep2 Hf2 Hf1 H := match goal with |- getr ?R ?k = _ => rewrite (Hf2 k), (Hf1 k) by reflexivity; exact H end.

Lemma trip : forall st regs m,
  LI st regs m -> (ty = CODES -> arr_get (t_work st) (t_sym st) < it_match ty) ->
  it_trip_ok X 288 320 1444 st = true ->
  (forall st', it_step X st = ItCont st' -> it_trip_ok X 288 320 1444 st' = true) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x74c)) : word) m s6a_rom)
                               (mkst R (it_pc (it_step X st)) m' s6a_rom)
   /\ it_post (it_step X st) R m'.
Proof using B FPI Hmx Hnx Hrod HrodW Hroot Hshdb Hshde Hshlb Hshle.
  fpi_facts FPI.
  intros st regs m (HK & HSt & HM & Hdr & Hlow & Hnxn) HcB Hok Hok'.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.trip_ok_facts _ _ _ _ _ Hok)
    as (Hsym & Hlen & Hdrop & Hcurr & Hhuff & Hnext & Hused & _ & _ & _ & Hfit & Hnl & Hnew).
  cbn [x_max x_lens x_lens_ofs x_ty x_table x_root itm_ctx] in Hnl, Hnew.
  destruct (trip_A B Hrod HrodW Hshlb Hshle Hshdb Hshde st regs m HK HSt HM Hok HcB)
    as (R5 & m3 & Hms5 & HM3 & HK5 & HS5 & A11 & A17).
  assert (Pl : 1 <= 2 ^ (t_len st - 1) <= 2 ^ 14) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; slia).
  assert (Hi2 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st < 2 ^ 15).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.it_incr_back_eq, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.shl32_1 by slia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.incr_range (t_huff st) 32 (2 ^ (t_len st - 1)) ltac:(slia)). slia. }
  destruct (blk_CT B st R5 m3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_tbl1 X st) HK5 HS5 HM3 A11 Hi2 ltac:(slia) Hlen Hhuff Hmx
              ltac:(intros Hc Hl; destruct (Hnl Hc Hl) as (N1 & _ & N3 & _); split; [exact N1 | exact N3]))
    as (R6 & m4 & Hms6 & HM4 & HK6 & B30 & B29 & B5 & B1 & B6 & Hfr6).
  assert (B17 : getr R6 17 = zw (2 ^ t_curr st)) by keep Hfr6 A17.

  pose proof HM4 as HM4'. destruct HM4' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs4).
  unfold fcells in Fs4. apply Forall_cons_iff in Fs4 as [_ Fs4].
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ _ Fs4) as (_ & _ & C32 & _ & _ & _ & _ & _ & C88 & _).
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.it_step_eq.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_brk X st) eqn:Ebrk.
  -
    exists R6, m4. split; [eapply mstepsF_trans; [exact Hms5 | exact Hms6]|].
    cbn [it_post]. unfold BRK, MSRk. cbn [t_sym t_drop t_huff t_len t_next t_count t_tbl t_work t_used t_low t_curr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_st1].
    assert (El : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_len X st = t_len st).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_brk in Ebrk. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_len. apply andb_prop in Ebrk as (E1 & E2). rewrite E1, E2. reflexivity. }
    split; [exact HK6|]. split; [exact (conj B6 (conj B5 (conj B29 B1)))|].
    split.
    { rewrite El. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sym. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small by slia. exact HM4. }
    split; [exact Hnxn|]. rewrite El.
    split; [slia|]. split; [slia|]. split; [|slia].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_huff. destruct (Z.eqb_spec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st) 0); cbn [negb]; [slia|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.land_le_r (t_huff st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st - 1) ltac:(slia) ltac:(slia)).
    pose proof (Z.land_nonneg (t_huff st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st - 1)) as [_ LN]. specialize (LN (or_introl (proj1 Hhuff))).
    slia.
  -
    assert (Hlen' : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_len X st <= 15).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_len. cbn [x_max x_lens x_lens_ofs itm_ctx].
      destruct (Z.eqb_spec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_c st) 0) as [Ec|Ec]; [destruct (Z.eqb_spec (t_len st) mx) as [Em|Em]|]; cbn [andb negb];
        try slia. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sym. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small by slia. destruct (Hnl Ec Em) as (_ & _ & _ & N4). slia. }
    assert (Hh' : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_huff st < 2 ^ 16).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_huff. destruct (Z.eqb_spec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st) 0); cbn [negb]; [slia|].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.land_le_r (t_huff st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st - 1) ltac:(slia) ltac:(slia)).
      pose proof (Z.land_nonneg (t_huff st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st - 1)) as [_ LN]. specialize (LN (or_introl (proj1 Hhuff))). slia. }
    destruct (blk_SBC B R6 m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_huff st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_len X st) (t_low st) HK6 B29 B6 C88 C32 Hh' ltac:(slia) Hroot
                ltac:(slia))
      as (R7 & Hms7 & C11 & C7 & Hfr7).
    assert (HK7 : KM R7) by (eapply KMb_frame; [| exact HK6 | exact Hfr7]; reflexivity).
    assert (Esub : ((root <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_len X st) && negb (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_huff st) (2 ^ root - 1) =? t_low st))
                   = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sub X st).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sub. cbn [x_root x_mask itm_ctx]. unfold itm_used. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.shl32_1 by slia. reflexivity. }
    rewrite Esub in Hms7.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sub X st) eqn:Esb; pose proof Esb as Esb0.
    2:{
      assert (Hst1 : it_step X st = ItCont (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_st1 X st)) by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.it_step_eq, Ebrk, Esb; reflexivity).
      pose proof (Hok' _ Hst1) as Hok1.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.trip_ok_facts _ _ _ _ _ Hok1) as (Hsym1 & _ & Hdrop1 & _).
      cbn [t_sym t_drop t_len OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_st1] in Hsym1, Hdrop1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sym in Hsym1. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small in Hsym1 by slia.
      destruct (blk_PR0 B R7 m4 _ _ _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_len X st) (t_drop st) (t_sym st + 1) (lowv (t_low st))
                  HK7 HM4 ltac:(keep Hfr7 B6) ltac:(keep Hfr7 B5) ltac:(keep Hfr7 B30) C11 Hdrop1 ltac:(slia) Hsym1)
        as (R8 & m5 & Hms8 & HM5 & HK8 & D10 & D12 & D5 & Hfr8).
      exists R8, m5. split.
      { eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|].
        eapply mstepsF_trans; [exact Hms7 | exact Hms8]. }
      cbn [it_post]. unfold LI, MSR.
      cbn [t_sym t_drop t_huff t_len t_next t_count t_tbl t_work t_used t_low t_curr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_st1].
      split; [exact HK8|].
      split.
      { split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sym; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small by slia; exact D10|].
        split; [exact D12|]. split; [keep2 Hfr8 Hfr7 B6|]. split; [exact D5|].
        split; [keep2 Hfr8 Hfr7 B29 | keep2 Hfr8 Hfr7 B1]. }
      split.
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sym. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small by slia.
        eapply ITM_incl; [exact HM5 | apply incl_tl; apply incl_refl]. }
      tauto. }

    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sub in Esb. cbn [x_root x_mask itm_ctx] in Esb. apply andb_prop in Esb as (Er & _). apply Z.ltb_lt in Er.
    assert (Etd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_drop X st = root).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_drop. cbn [x_root itm_ctx]. destruct Hdr as [-> | ->]; [reflexivity|].
      destruct (Z.eqb_spec root 0); [slia | reflexivity]. }
    set (len' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_len X st) in *.
    assert (Ecurr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_curr X st
                    = fst (loopZ 16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.curr_body (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_count st) root mx) (len' - root, 2 ^ (len' - root)))).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_curr. rewrite Etd, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.it_subtable_curr_eq. cbn [x_max itm_ctx]. fold len'.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small by slia. rewrite Z.shiftl_1_l.
      assert (1 <= 2 ^ (len' - root) <= 2 ^ 14) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; slia).
      rewrite swrap32_id by slia. reflexivity. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.curr_result_range (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_count st) root mx 16 (len' - root) (2 ^ (len' - root))
                ltac:(slia) ltac:(slia) ltac:(slia) ltac:(slia) ltac:(slia)) as (CR1 & CR2 & CR3).
    rewrite <- Ecurr in CR1, CR2, CR3. set (cu := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_curr X st) in *.
    assert (C7' : getr R7 7 = zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_low X st)).
    { rewrite (C7 Er). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_low. cbn [x_mask itm_ctx]. unfold itm_used. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.shl32_1 by slia.
      reflexivity. }
    assert (Pc : 1 <= 2 ^ t_curr st <= 2 ^ 15) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; slia).
    assert (Hhd0 : 0 <= Z.shiftr (t_huff st) (t_drop st)) by (apply Z.shiftr_nonneg; slia).
    assert (Pi : 2 ^ (t_len st - t_drop st) <= 2 ^ t_curr st) by (apply Z.pow_le_mono_r; slia).
    rewrite !Z.shiftl_1_l in Hfit.
    destruct (blk_NS0 B R7 m4 _ _ _ _ _ _ _ _ _ (t_drop st) len' (2 ^ t_curr st) (t_next st)
                HK7 ltac:(keep Hfr7 B5) ltac:(keep Hfr7 B6) ltac:(keep Hfr7 B17) ltac:(keep Hfr7 B1) HM4 Hdr
                ltac:(slia) ltac:(slia) Hmx ltac:(slia) ltac:(slia))
      as (R8 & m5 & Hms8 & HM5 & HK8 & D16 & D12 & D5 & Hfr8).

    pose proof HM5 as HM5'. destruct HM5' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs5).
    unfold fcells in Fs5. apply Forall_cons_iff in Fs5 as [_ Fs5].
    destruct (SVM_cells _ _ _ _ _ _ _ _ _ _ Fs5) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C112 & _).
    assert (HA94 : exists R10 m6, mstepsF s6a_segs RNG (mkst R8 (if len' <? mx then ((waddr! (AddrAU.f_inflate_table + 0xa30)) : word)
                                                       else ((waddr! (AddrAU.f_inflate_table + 0xa94)) : word)) m5 s6a_rom)
                                          (mkst R10 ((waddr! (AddrAU.f_inflate_table + 0xa94)) : word) m6 s6a_rom)
                   /\ KM R10
                   /\ IM65 m6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_count st) (t_work st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_tbl1 X st) NXT bt
                        ((64, 8%nat, (t_len st - t_drop st) * 256)
                           :: SVM S F root ty (t_used st) (lowv (t_low st)) cu (t_sym st + 1))
                   /\ (forall r, reg_in r [5; 10; 11; 17; 31]%bv = false -> getr R10 r = getr R8 r)).
    { destruct (Z.ltb_spec len' mx) as [Elt|Ege].
      - assert (Pl' : 1 <= 2 ^ (len' - root)) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; slia).
        destruct (D5 Elt) as (D17 & D31 & D11).
        destruct (nsl_loop B (root:=root) (mx:=mx) (bt:=bt) (Z.to_nat (mx - len' - 1)) R8 m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_count st) (t_work st)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_tbl1 X st) NXT
                    ((64, 8%nat, (t_len st - t_drop st) * 256)
                       :: SVM S F root ty (t_used st) (lowv (t_low st)) (len' - root) (t_sym st + 1))
                    len' (2 ^ (len' - root)) 16 ltac:(rewrite Z2Nat.id by slia; slia)
                    ltac:(rewrite Z2Nat.id by slia; slia) HK8 HM5 C112 D11 D17 D16 D31 ltac:(slia) Er ltac:(slia) ltac:(slia))
          as (R9 & Hms9 & HK9 & E16 & E31 & Hfr9).
        rewrite <- Ecurr in E31. fold cu in E31.
        destruct (blk_NS1 B R9 m5 _ _ _ _ _ _ _ _ _ cu HK9 E31 ltac:(slia) HM5) as (R10 & m6 & Hms10 & HM6 & Hfr10).
        exists R10, m6. split; [eapply mstepsF_trans; [exact Hms9 | exact Hms10]|].
        split; [eapply KMb_frame; [| exact HK9 | exact Hfr10]; reflexivity|].
        split; [exact HM6|].
        intros r Hr'. rewrite (Hfr10 r ltac:(eapply reg_in_sub; [| exact Hr']; reflexivity)).
        apply Hfr9. exact Hr'.
      - assert (Ec : cu = len' - root) by (apply CR3; slia).
        exists R8, m5. split; [apply mstepsF_refl|]. split; [exact HK8|].
        split; [rewrite Ec; exact HM5|]. intros r _; reflexivity. }
    destruct HA94 as (R10 & m6 & Hms10 & HK10 & HM6 & Hfr10).
    assert (Hcu : 1 <= cu <= 14) by (clear - Hlen' Er CR1 CR2 CR3 Hroot Hmx; slia).
    pose proof HM6 as HM6'. destruct HM6' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs6).
    unfold fcells in Fs6. apply Forall_cons_iff in Fs6 as [_ Fs6].
    destruct (SVM_cells _ _ _ _ _ _ _ _ _ _ Fs6) as (_ & _ & _ & C40 & _ & _ & _ & _ & _ & C96 & _).
    destruct (blk_NS2a B R10 m6 cu (t_used st) HK10 C96 C40 ltac:(slia) Hused)
      as (R11 & Hms11 & HK11 & H10 & H5 & Hfr11).
    assert (Eused : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_used X st = t_used st + 2 ^ cu).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_used. fold cu. rewrite Z.shiftl_1_l.
      assert (Pw : 2 ^ cu <= 2 ^ 14) by (apply Z.pow_le_mono_r; slia). rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small by (clear - Hused Hcu Pw; slia). reflexivity. }
    cbn [x_ty itm_ctx]. rewrite Eused.
    destruct (it_not_enough ty (t_used st + 2 ^ cu)) eqn:Ene.
    +
      exists R11, m6. split.
      { eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|]. eapply mstepsF_trans; [exact Hms7|].
        eapply mstepsF_trans; [exact Hms8|]. eapply mstepsF_trans; [exact Hms10 | exact Hms11]. }
      cbn [it_post]. unfold FAIL. cbn [t_count t_tbl t_work OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_st2].
      split; [exact HK11|]. split; [exact (H10 eq_refl)|].
      eexists. split; [exact HM6 | apply SVin_b; reflexivity].
    +
      assert (Hst3 : it_step X st = ItCont (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_st3 X st)).
      { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.it_step_eq, Ebrk, Esb0. cbn [x_ty itm_ctx]. rewrite Eused, Ene. reflexivity. }
      assert (Enx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_next st = t_next st + 2 ^ t_curr st).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_next, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_fill. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.shl32_1 by slia. reflexivity. }
      pose proof (Hok' _ Hst3) as Hok3.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.trip_ok_facts _ _ _ _ _ Hok3) as (Hsym3 & _ & _ & Hcurr3 & Hhuff3 & _ & _ & _ & _ & _ & Hfit3 & _ & _).
      cbn [t_sym t_next t_huff t_drop t_curr t_len OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_st3] in Hsym3, Hcurr3, Hhuff3, Hfit3.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sym in Hsym3. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small in Hsym3 by slia.
      rewrite Etd, Enx in Hfit3. rewrite Etd in Hcurr3. fold len' cu in Hcurr3, Hfit3. rewrite !Z.shiftl_1_l in Hfit3.
      assert (Hsh : 0 <= Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_huff st) root) by (apply Z.shiftr_nonneg; slia).
      assert (Pm : 2 ^ (len' - root) <= 2 ^ cu) by (apply Z.pow_le_mono_r; slia).
      destruct (Hnew (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_st3 X st) Hst3) as (Hlo' & _ & _).
      { right. cbn [t_next OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_st3]. rewrite Enx. slia. }
      cbn [t_low OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_st3] in Hlo'.
      assert (Hlw : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_low X st < 2 ^ 15).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_low. cbn [x_mask itm_ctx]. unfold itm_used. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.shl32_1 by slia.
        assert (Pr : 2 ^ root <= 2 ^ 15) by (apply Z.pow_le_mono_r; slia).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.land_le_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_huff st) (2 ^ root - 1) ltac:(slia) ltac:(slia)) as Pl15.
        pose proof (Z.land_nonneg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_huff st) (2 ^ root - 1)) as [_ LN]. specialize (LN (or_introl (proj1 Hh'))). clear - Pr Pl15 LN; slia. }
      assert (Pcu : 2 ^ cu <= 2 ^ 14) by (apply Z.pow_le_mono_r; slia).
      pose proof (blk_NS2b B R11 m6 _ _ _ _ _ _ _ cu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_low X st) (t_next st + 2 ^ t_curr st) (t_used st + 2 ^ cu)
                  HK11 HM6 H5) as NS2b.
      specialize (NS2b ltac:(clear NS2b; rewrite (Hfr11 7%bv), (Hfr10 7%bv), (Hfr8 7%bv) by reflexivity; exact C7')).
      specialize (NS2b ltac:(clear NS2b; rewrite (Hfr11 12%bv), (Hfr10 12%bv) by reflexivity; exact D12)).
      specialize (NS2b ltac:(clear - Hused Pcu Hcu; slia)).
      specialize (NS2b Hcu Hlw Hroot).
      specialize (NS2b ltac:(clear - Hnx Hnxn Pc; slia)).
      specialize (NS2b ltac:(clear - Hlo'; slia)).
      specialize (NS2b ltac:(clear - Hfit3 Hsh Pm Hnx; slia)).
      specialize (NS2b ltac:(clear - Hfit3 Hsh Pm; slia)).
      destruct NS2b as (R12 & m7 & Hms12 & HM7 & HK12 & J1 & Hfr12).
      destruct (blk_PR B R12 m7 _ _ _ _ _ _ _ _ _ len' root (t_sym st + 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_low X st) HK12 HM7
                  ltac:(rewrite (Hfr12 6%bv), (Hfr11 6%bv), (Hfr10 6%bv), (Hfr8 6%bv) by reflexivity; keep Hfr7 B6)
                  ltac:(rewrite (Hfr12 16%bv), (Hfr11 16%bv), (Hfr10 16%bv) by reflexivity; exact D16)
                  ltac:(rewrite (Hfr12 30%bv), (Hfr11 30%bv), (Hfr10 30%bv), (Hfr8 30%bv) by reflexivity; keep Hfr7 B30)
                  ltac:(rewrite (Hfr12 7%bv), (Hfr11 7%bv), (Hfr10 7%bv), (Hfr8 7%bv) by reflexivity; exact C7')
                  ltac:(slia) ltac:(slia) Hsym3)
        as (R13 & m8 & Hms13 & HM8 & HK13 & K10 & K12 & K5 & Hfr13).
      exists R13, m8. split.
      { eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|]. eapply mstepsF_trans; [exact Hms7|].
        eapply mstepsF_trans; [exact Hms8|]. eapply mstepsF_trans; [exact Hms10|].
        eapply mstepsF_trans; [exact Hms11|]. eapply mstepsF_trans; [exact Hms12 | exact Hms13]. }
      cbn [it_post]. unfold LI, MSR.
      cbn [t_sym t_drop t_huff t_len t_next t_count t_tbl t_work t_used t_low t_curr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_st3].
      split; [exact HK13|].
      split.
      { split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sym; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small by slia; exact K10|].
        split; [rewrite Etd; exact K12|].
        split; [rewrite (Hfr13 6%bv), (Hfr12 6%bv), (Hfr11 6%bv), (Hfr10 6%bv), (Hfr8 6%bv) by reflexivity; keep Hfr7 B6|].
        split; [rewrite Etd; exact K5|].
        split; [rewrite (Hfr13 29%bv), (Hfr12 29%bv), (Hfr11 29%bv), (Hfr10 29%bv), (Hfr8 29%bv) by reflexivity;
                keep Hfr7 B29|].
        rewrite Enx. rewrite (Hfr13 1%bv) by reflexivity. exact J1. }
      split.
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_tbl2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_sym. cbn [x_table x_root itm_ctx]. rewrite Enx, Eused, lowv_small by slia.
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.wrap32_small by slia.
        eapply ITM_incl; [exact HM8 | apply incl_tl; apply incl_refl]. }
      split; [right; exact Etd|]. split; [right; exact Hlw|]. rewrite Enx.
      clear - Hnx Hnxn Hnext Pc Hfit3 Hsh Pm; slia.
Qed.

Lemma main_loop : forall k st regs m,
  LI st regs m -> PI st -> it_loop_ok k X 288 320 1444 st = true ->
  exists R m', match it_loop_n X (Z.of_nat k) st with
               | inl st' => mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x74c)) : word) m s6a_rom)
                                            (mkst R ((waddr! (AddrAU.f_inflate_table + 0xbf8)) : word) m' s6a_rom)
                            /\ BRK st' R m' /\ (t_huff st' <> 0 -> 0 <= t_next st' + t_huff st' < 1444)
               | inr st' => mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x74c)) : word) m s6a_rom)
                                            (mkst R ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word) m' s6a_rom)
                            /\ FAIL st' R m'
               end.
Proof using B FPI Hmx Hnx Hrod HrodW Hroot Hshdb Hshde Hshlb Hshle PIs PIw.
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
