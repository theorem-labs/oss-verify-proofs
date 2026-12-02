(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            2 border Require(s) re-pointed at the twin's D17b/ texts, 15 line(s) changed; nothing else differs *)
(* reloc14 8886f5dee023c347e3eef83844369504 *)
(* b1 (                ), seat of             ,             It6a_16 re-walked onto the both image (ASan + UBSan).
   The both trip's first half is the head + 0x74c to + 0x8f0, made of the both blocks HD0 / HDX (It6a_9: the op is the
   register's low byte, a2 = len - drop is kept in MSRj), RP0 / rp_loop (It6a_10: the trip's scratch slot 64 =
   (len - drop) << 8 joins the slot list) and IB0 / ib_loop (It6a_11). What leaves: the table tr_tbl1, the registers
   that outlive the join (MSRk), a1 = tr_incr2 and a7 = 1 << curr (read by the new-sub-table branch). No MTR: the
   both code keeps the type in s7 (in KM). *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's main loop, one trip's first half (            +0x630 -> +0x780):
   the entry's op / val (HD0 / HDX), its replication (RP0 / rp_loop: the table becomes the model's tr_tbl1) and the
   backward increment (IB0 / ib_loop: a1 = tr_incr2). The model's side: I6S/S_It0 (tr_here, tr_tbl1, tr_incr2,
   trip_ok_facts). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_11.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the model's here is code_pack of the raw op / val registers *)
Lemma wrap8_idem : forall z, wrap8 (wrap8 z) = wrap8 z.
Proof. intros z. rewrite !wrap8_mod. apply Z.mod_mod. lia. Qed.
Lemma code_pack_w8 : forall a b c, code_pack (wrap8 a) (wrap8 b) c = code_pack a b c.
Proof. intros a b c. unfold code_pack. rewrite !wrap8_idem. reflexivity. Qed.
(* both: the op register holds the raw op's low byte *)
Lemma code_pack_m8 : forall a b c, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_pack (a mod 2 ^ 8) b c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_pack a b c.
Proof. intros a b c. rewrite <- (wrap8_mod a). unfold code_pack. rewrite wrap8_idem. reflexivity. Qed.

Lemma tr_here_eq : forall ty lens lo nx root mx st,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_here (itm_ctx ty lens lo nx root mx) st
  = code_pack (hd_op ty (t_work st) (arr_get (t_work st) (t_sym st))) (t_len st - t_drop st)
              (hd_val ty (t_work st) (arr_get (t_work st) (t_sym st))).
Proof.
  intros. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_here, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_op, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_val, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_ov, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_hb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_w, hd_op, hd_val.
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
Local Notation KM := (KMb spb s1 pb S lo F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st)).
(* the slot list of a trip after the join: slot 64 holds (len - drop) << 8 *)
Local Notation SVt st := ((64, 8%nat, (t_len st - t_drop st) * 256) :: SVm st).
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
  - split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.lext_range | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.lbase_range]; lia.
  - split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.dext_range | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.dbase_range]; lia.
Qed.

(** + 0x74c -> + 0x8f0 (both): the entry replicated, incr found *)
Lemma trip_A : forall st regs m,
  KM regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.MSR S st regs -> IM65 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_tbl st) NXT bt (SVm st) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.it_trip_ok X 288 320 1444 st = true -> (ty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODES -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_sym st) < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_match ty) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x74c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x8f0)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ IM65 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_count st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_tbl1 X st) NXT bt (SVt st)
   /\ KM R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_10.MSRk S st R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2 st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_curr st).
Proof.
  fpi_facts FPI.
  intros st regs m HK HSt HM Hok HcB.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.trip_ok_facts _ _ _ _ _ Hok)
    as (Hsym & Hlen & Hdrop & Hcurr & Hhuff & Hnext & Hused & Hmin & Hw & Hext & Hfit & _ & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_w in Hw, Hext. cbn [x_ty itm_ctx] in Hext.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & Bw & _).
  set (w := arr_get (t_work st) (t_sym st)) in *.
  destruct (hd_rng (t_work st) w Bw Hw Hext) as (Hop & Hval).
  (* HD: t2 = the raw op's low byte, a0 = the raw val at + 0x804 *)
  assert (HD : exists R1, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x74c)) : word) m s6a_rom)
                                       (mkst R1 ((waddr! (AddrAU.f_inflate_table + 0x804)) : word) m s6a_rom)
               /\ KM R1 /\ MSRj S st R1 /\ getr R1 7 = zw (hd_op ty (t_work st) w mod 2 ^ 8)
               /\ getr R1 10 = zw (hd_val ty (t_work st) w)).
  { destruct (blk_HD0 B st regs m HK HSt HM ltac:(lia)) as (R0 & Hms0 & HK0 & HS0 & Hcase & Hb & _).
    fold w in Hms0, Hcase, Hb.
    destruct ((w + 1 <? it_match ty) || negb (it_match ty <=? w)) eqn:Ec.
    - destruct (Hcase eq_refl) as (A7 & A10). exists R0. split; [exact Hms0|]. tauto.
    - assert (Hge : it_match ty <= w).
      { apply orb_false_iff in Ec as (_ & E2). apply negb_false_iff in E2. apply Z.leb_le. exact E2. }
      destruct (Hb Hge) as (A10 & A16).
      assert (Hrodm : rod6a_clear m) by exact (ITM_rod _ _ _ _ _ _ _ _ Hrod HrodW HM).
      (* both: the four static tables stand between lbase and dext + 64, written by their names *)
      assert (AL : forall P n, P + n <= DEXT_A + 64 -> LBASE_A <= P -> amem_rng P n)
        by (intros P n H1 H2; unfold DEXT_A, LBASE_A in H1, H2; left; unfold SHB; split; lia).
      destruct (blk_HDX B st R0 m HK0 HS0 HM ltac:(lia) Hge (Hext Hge) HcB A10 A16 Hrodm
                  (ITM_shz B _ _ _ _ _ _ _ _ _ _ HM
                     (AL LBASE_A 62 ltac:(unfold LBASE_A, DEXT_A; lia) ltac:(unfold LBASE_A; lia))
                     ltac:(unfold LBASE_A; lia) ltac:(lia) Hshlb)
                  (ITM_shz B _ _ _ _ _ _ _ _ _ _ HM
                     (AL LEXT_A 62 ltac:(unfold LEXT_A, DEXT_A; lia) ltac:(unfold LEXT_A, LBASE_A; lia))
                     ltac:(unfold LEXT_A; lia) ltac:(lia) Hshle)
                  (ITM_shz0 B _ _ _ _ _ _ _ _ _ _ HM
                     (AL DBASE_A 64 ltac:(unfold DBASE_A, DEXT_A; lia) ltac:(unfold DBASE_A, LBASE_A; lia))
                     ltac:(lia) Hshdb)
                  (ITM_shz0 B _ _ _ _ _ _ _ _ _ _ HM
                     (AL DEXT_A 64 ltac:(unfold DEXT_A; lia) ltac:(unfold DEXT_A, LBASE_A; lia))
                     ltac:(lia) Hshde))
        as (R1 & Hms1 & HK1 & HS1 & A7 & A10' & _).
      exists R1. split; [eapply mstepsF_trans; [exact Hms0 | exact Hms1]|]. tauto. }
  destruct HD as (R1 & Hms1 & HK1 & HS1 & A7 & A10).
  pose proof HS1 as HS1'. destruct HS1' as (E12 & E6 & E5 & E29 & E1).
  assert (HSk1 : MSRk S st R1) by (unfold MSRk; tauto).
  (* RP: the table becomes tr_tbl1 *)
  destruct (hd_bounds B st ltac:(lia) Hhuff) as (_ & Hhd).
  assert (Pi : 1 <= 2 ^ (t_len st - t_drop st) <= 2 ^ t_curr st) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia).
  assert (Pf : 2 ^ t_curr st <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  rewrite !Z.shiftl_1_l in Hfit.
  assert (Hop8 : 0 <= hd_op ty (t_work st) w mod 2 ^ 8 < 2 ^ 8) by (apply Z.mod_pos_bound; lia).
  destruct (blk_RP0 B st R1 m (hd_op ty (t_work st) w mod 2 ^ 8) (hd_val ty (t_work st) w)
              HK1 HSk1 E12 HM A7 A10 Hop8 Hval Hdrop ltac:(lia) Hcurr Hhuff Hnext Hfit)
    as (R2 & m2 & Hms2 & HM2 & HK2 & HS2 & B30 & B25 & B7 & B11 & B17 & B31 & Hfr2).
  set (q := 2 ^ (t_curr st - (t_len st - t_drop st))).
  assert (Eq : 2 ^ t_curr st = q * 2 ^ (t_len st - t_drop st)) by (unfold q; rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (Hq : 1 <= q) by (unfold q; change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  destruct (rp_loop B (Z.to_nat (q - 1)) st R2 m2 (t_tbl st)
              (code_pack (hd_op ty (t_work st) w mod 2 ^ 8) (t_len st - t_drop st) (hd_val ty (t_work st) w))
              (2 ^ t_curr st) (2 ^ t_curr st) (SVt st)
              ltac:(rewrite Z2Nat.id by lia; lia) ltac:(rewrite Z2Nat.id by lia; nia)
              HK2 HS2 HM2 ltac:(reflexivity) B30 B25 B7 B11 B31 (code_pack_rng _ _ _) Hdrop ltac:(lia) ltac:(lia) Pf
              ltac:(lia) Hnext ltac:(lia))
    as (R3 & m3 & Hms3 & HM3 & HK3 & HS3 & Hfr3).
  (* IB *)
  pose proof HS3 as HS3'. destruct HS3' as (S6 & _ & S29 & _).
  destruct (blk_IB0 B R3 m3 (t_len st) S6 Hlen) as (R4 & Hms4 & D10 & Hfr4).
  assert (Pl : 1 <= 2 ^ (t_len st - 1) <= 2 ^ 14) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia).
  destruct (ib_loop B 15 R4 m3 (2 ^ (t_len st - 1)) (t_huff st) 32 ltac:(change (2 ^ Z.of_nat 15) with (2 ^ 15); lia)
              ltac:(cbn; lia) ltac:(lia) D10 ltac:(rewrite (Hfr4 29%bv) by reflexivity; exact S29) Hhuff)
    as (R5 & Hms5 & D11 & Hfr5).
  exists R5, m3. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
    eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
  split.
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_tbl1. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.it_fill_eq, tr_here_eq. fold w.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_fill, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_hb.
    rewrite code_pack_m8 in HM3.
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.shl32_1 (t_curr st)), <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.shl32_1 (t_len st - t_drop st)) in HM3 by lia. exact HM3. }
  split; [eapply KMb_frame; [| eapply KMb_frame; [| exact HK3 | exact Hfr4] | exact Hfr5]; reflexivity|].
  split.
  { destruct HS3 as (F6 & F5 & F29 & F1). unfold MSRk.
    repeat split; match goal with |- getr R5 ?k = _ => rewrite (Hfr5 k), (Hfr4 k) by reflexivity end; assumption. }
  split; [rewrite D11; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.tr_incr2; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.it_incr_back_eq, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6S.S_It0.shl32_1 by lia; reflexivity|].
  rewrite (Hfr5 17%bv), (Hfr4 17%bv), (Hfr3 17%bv) by reflexivity. exact B17.
Qed.
End Walk.
End FXG.
