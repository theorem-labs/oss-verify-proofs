(* reloc14 8886f5dee023c347e3eef83844369504 *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's main loop, one trip's first half (            +0x630 -> +0x780):
   the entry's op / val (HD0 / HDX), its replication (RP0 / rp_loop: the table becomes the model's tr_tbl1) and the
   backward increment (IB0 / ib_loop: a1 = tr_incr2). The model's side: I6S/S_It0 (tr_here, tr_tbl1, tr_incr2,
   trip_ok_facts). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA It6a_1 It6a_7 It6a_8 It6a_9 It6a_10 It6a_11.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** the model's here is code_pack of the raw op / val registers *)
Lemma wrap8_idem : forall z, wrap8 (wrap8 z) = wrap8 z.
Proof. intros z. rewrite !wrap8_mod. apply Z.mod_mod. lia. Qed.
Lemma code_pack_w8 : forall a b c, code_pack (wrap8 a) (wrap8 b) c = code_pack a b c.
Proof. intros a b c. unfold code_pack. rewrite !wrap8_idem. reflexivity. Qed.

Lemma tr_here_eq : forall ty lens lo nx root mx st,
  S_It0.tr_here (itm_ctx ty lens lo nx root mx) st
  = code_pack (hd_op ty (t_work st) (arr_get (t_work st) (t_sym st))) (t_len st - t_drop st)
              (hd_val ty (t_work st) (arr_get (t_work st) (t_sym st))).
Proof.
  intros. unfold S_It0.tr_here, S_It0.tr_op, S_It0.tr_val, S_It0.tr_ov, S_It0.tr_hb, S_It0.tr_w, hd_op, hd_val.
  cbn [x_ty itm_ctx].
  destruct (_ + 1 <? it_match ty); [|destruct (it_match ty <=? _)]; cbn [fst snd]; unfold code_pack; rewrite ?wrap8_idem; reflexivity.
Qed.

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
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (shl32 1 (t_curr st))).
Local Notation NXT := (S + 1384 + 4 * nx).
Local Notation X := (itm_ctx ty lens lo nx root mx).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.

(** the raw op / val are u16s *)
Lemma hd_rng : forall wk w, (forall i, 0 <= i < 288 -> 0 <= arr_get wk i < 65536) -> 0 <= w < 65536 ->
  (it_match ty <= w -> w - it_match ty < it_ext_len ty 288) ->
  0 <= hd_op ty wk w < 65536 /\ 0 <= hd_val ty wk w < 65536.
Proof.
  intros wk w Bw Hw He. unfold hd_op, hd_val.
  destruct (Z.ltb_spec (w + 1) (it_match ty)); [lia|].
  destruct (Z.leb_spec (it_match ty) w) as [Hm|Hm]; [|lia]. specialize (He Hm).
  destruct ty; cbn [it_extra it_base it_match it_ext_len] in *.
  - split; apply Bw; lia.
  - split; [apply S_It0.lext_range | apply S_It0.lbase_range]; lia.
  - split; [apply S_It0.dext_range | apply S_It0.dbase_range]; lia.
Qed.

(** +0x630 -> +0x780: the entry replicated, incr found *)
Lemma trip_A : forall st regs m,
  KM regs -> MSR S st regs -> MTR ty regs -> IM65 m (t_count st) (t_work st) (t_tbl st) NXT bt (SVm st) ->
  it_trip_ok X 288 320 1444 st = true -> (ty = CODES -> arr_get (t_work st) (t_sym st) < it_match ty) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x684)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_table + 0x7d0)) : word) m' s6a_rom)
   /\ IM65 m' (t_count st) (t_work st) (S_It0.tr_tbl1 X st) NXT bt (SVm st)
   /\ KM R /\ MSR S st R /\ getr R 11 = zw (S_It0.tr_incr2 st) /\ getr R 6 = zw (t_len st - t_drop st)
   /\ getr R 25 = zw 1.
Proof.
  fpi_facts FPI.
  intros st regs m HK HSt HT HM Hok HcB.
  destruct (S_It0.trip_ok_facts _ _ _ _ _ Hok)
    as (Hsym & Hlen & Hdrop & Hcurr & Hhuff & Hnext & Hused & Hmin & Hw & Hext & Hfit & _ & _).
  unfold S_It0.tr_w in Hw, Hext. cbn [x_ty itm_ctx] in Hext.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & Bw & _).
  set (w := arr_get (t_work st) (t_sym st)) in *.
  destruct (hd_rng (t_work st) w Bw Hw Hext) as (Hop & Hval).
  (* HD: ra / t3 = the raw op / val at +0x6c0 *)
  assert (HD : exists R1, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x684)) : word) m s6a_rom)
                                       (mkst R1 ((waddr! (AddrA.f_inflate_table + 0x710)) : word) m s6a_rom)
               /\ KM R1 /\ MSR S st R1 /\ getr R1 1 = zw (hd_op ty (t_work st) w) /\ getr R1 28 = zw (hd_val ty (t_work st) w)).
  { destruct (blk_HD0 B st regs m HK HSt HT HM ltac:(lia)) as (R0 & Hms0 & HK0 & HS0 & Hcase & Hb & _).
    fold w in Hms0, Hcase, Hb.
    destruct ((w + 1 <? it_match ty) || negb (it_match ty <=? w)) eqn:Ec.
    - destruct (Hcase eq_refl) as (A1 & A28). exists R0. split; [exact Hms0|]. tauto.
    - assert (Hge : it_match ty <= w).
      { apply orb_false_iff in Ec as (_ & E2). apply negb_false_iff in E2. apply Z.leb_le. exact E2. }
      destruct (Hb Hge) as (A10 & A11).
      assert (Hrodm : rod6a_clear m) by exact (ITM_rod _ _ _ _ _ _ _ _ Hrod HrodW HM).
      assert (AL : forall P n, P + n <= (AddrA.d_inflate_table__dext + 0x40) -> AddrA.d_infback____str__5 <= P -> amem_rng P n) by (intros; left; unfold SHB; split; lia).
      destruct (blk_HDX B st R0 m HK0 HS0 HM ltac:(lia) Hge (Hext Hge) HcB A10 A11 Hrodm
                  (ITM_shz B _ _ _ _ _ _ _ _ _ _ HM (AL LBASE_A 62 ltac:(unfold LBASE_A; lia) ltac:(unfold LBASE_A; lia))
                     ltac:(unfold LBASE_A; lia) ltac:(lia) Hshlb)
                  (ITM_shz B _ _ _ _ _ _ _ _ _ _ HM (AL LEXT_A 62 ltac:(unfold LEXT_A; lia) ltac:(unfold LEXT_A; lia))
                     ltac:(unfold LEXT_A; lia) ltac:(lia) Hshle)
                  (ITM_shz0 B _ _ _ _ _ _ _ _ _ _ HM (AL DBASE_A 64 ltac:(unfold DBASE_A; lia) ltac:(unfold DBASE_A; lia))
                     ltac:(lia) Hshdb)
                  (ITM_shz0 B _ _ _ _ _ _ _ _ _ _ HM (AL DEXT_A 64 ltac:(unfold DEXT_A; lia) ltac:(unfold DEXT_A; lia))
                     ltac:(lia) Hshde))
        as (R1 & Hms1 & HK1 & HS1 & A1 & A28 & _).
      exists R1. split; [eapply mstepsF_trans; [exact Hms0 | exact Hms1]|]. tauto. }
  destruct HD as (R1 & Hms1 & HK1 & HS1 & A1 & A28).
  (* RP: the table becomes tr_tbl1 *)
  destruct (hd_bounds B st ltac:(lia) Hhuff) as (_ & Hhd).
  assert (Pi : 1 <= 2 ^ (t_len st - t_drop st) <= 2 ^ t_curr st) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia).
  assert (Pf : 2 ^ t_curr st <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  rewrite !Z.shiftl_1_l in Hfit.
  destruct (blk_RP0 B st R1 m _ _ HK1 HS1 HM A1 A28 Hdrop ltac:(lia) Hcurr Hhuff Hnext Hfit)
    as (R2 & Hms2 & HK2 & HS2 & B1 & B28 & B7 & B25 & B6 & B29 & B10 & _).
  set (q := 2 ^ (t_curr st - (t_len st - t_drop st))).
  assert (Eq : 2 ^ t_curr st = q * 2 ^ (t_len st - t_drop st)) by (unfold q; rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (Hq : 1 <= q) by (unfold q; change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  destruct (rp_loop B (Z.to_nat (q - 1)) st R2 m (t_tbl st) _ _ (2 ^ t_curr st) (2 ^ t_curr st)
              ltac:(rewrite Z2Nat.id by lia; lia) ltac:(rewrite Z2Nat.id by lia; nia)
              HK2 HS2 HM B1 B28 B7 B25 B6 B29 B10 Hop Hval Hdrop ltac:(lia) ltac:(lia) Pf ltac:(lia) Hnext ltac:(lia))
    as (R3 & m3 & Hms3 & HM3 & HK3 & HS3 & C1 & C28 & C7 & C25 & C6 & C29 & _).
  (* IB *)
  pose proof HS3 as HS3'. destruct HS3' as (_ & _ & S24 & S15 & _).
  destruct (blk_IB0 B R3 m3 (t_len st) S15 Hlen) as (R4 & Hms4 & D10 & D28 & Hfr4).
  assert (Pl : 1 <= 2 ^ (t_len st - 1) <= 2 ^ 14) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia).
  destruct (ib_loop B 15 R4 m3 (2 ^ (t_len st - 1)) (t_huff st) 32 ltac:(change (2 ^ Z.of_nat 15) with (2 ^ 15); lia)
              ltac:(cbn; lia) ltac:(lia) D10 ltac:(rewrite (Hfr4 24%bv) by reflexivity; exact S24) Hhuff)
    as (R5 & Hms5 & D11 & Hfr5).
  exists R5, m3. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
    eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
  split.
  { unfold S_It0.tr_tbl1. rewrite S_It0.it_fill_eq, tr_here_eq. fold w.
    unfold S_It0.tr_incr, S_It0.tr_fill, S_It0.tr_hb.
    rewrite <- (S_It0.shl32_1 (t_curr st)), <- (S_It0.shl32_1 (t_len st - t_drop st)) in HM3 by lia. exact HM3. }
  split; [eapply KMb_frame; [| eapply KMb_frame; [| exact HK3 | exact Hfr4] | exact Hfr5]; reflexivity|].
  split.
  { destruct HS3 as (E31 & E5 & E24 & E15 & E30). unfold MSR.
    repeat split; match goal with |- getr R5 ?k = _ => rewrite (Hfr5 k), (Hfr4 k) by reflexivity end; assumption. }
  split; [rewrite D11; unfold S_It0.tr_incr2; rewrite S_It0.it_incr_back_eq, S_It0.shl32_1 by lia; reflexivity|].
  split; [rewrite (Hfr5 6%bv), (Hfr4 6%bv) by reflexivity; exact C7|].
  rewrite (Hfr5 25%bv) by reflexivity. exact D28.
Qed.
End Walk.
End FXG.
