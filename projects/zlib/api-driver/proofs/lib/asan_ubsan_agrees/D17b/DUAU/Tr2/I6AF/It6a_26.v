(*                      SPEED edition 2 for           (helper of                         ), proof only, statements
   SAME: the ASan twin's      method (                                    ,            ) on the AU text: nlia_k / lia_k
   (nlia over the numbers bundle NUMf / NUMr alone first, the whole-context tactic as the fallback), the HMS premises
   one per goal; Proof-using pins from Set Suggest Proof Using over          's          (the             rule). *)
(*                      SPEED edition for           (helper of                         ), proof only, statements SAME:
   the two ep_kept membership goals (in post_fake / post_real) by right + exact Hk (Hk lists the tail of ep_kept) instead
   of tauto (16.5 + 7.4 s u). The destruct of GSf first keeps the old proofs' use of that Section hypothesis (tauto
   destructed it), so both lemmas keep GSf as a premise after End Section: the same statements. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*     (          P1,               ): the 11-15 decimal address literals named in          's ASan r2 forms (AddrAU names;
   addr! = Lib.AddrEval, the value as a literal): image range img_lo / img_hi, A_SHGOT / A_SHVAR, img_hi / 8, the order table
   d_inflateBack__order; values (u16 bounds, loop bounds, FAKESZ / 8) are kept. *)
(* RETARGET /     (          P1b,                ): inflate_table's static tables named (11-15 AddrA d_inflate_table__* l.2447-2450
   -> AddrAU l.2428-2431; range end dext + 0x40) and their shadow offsets SHB + table / 8 as addr! forms. *)
(*                             (      ): over                                                            1 border Require(s) re-pointed at the twin's D17b/ texts, 19 line(s) changed; nothing else differs *)
(* reloc17b 747879b0fea4562cca820faa814e8f13 *)
(* reloc14 04688e698e2218716568ce4a685a9253 *)
(* b1 (                ), seat of             ,             It6a_26 on the both image (ASan + UBSan). The
   composition is the ASan one with the both numbers: the stack window is b2's both ITSTK_a (256 + 16 + 160 + 4096),
   its shadow one eighth; the save area hangs at usp minus the both frame size, its slots + 152 .. + 256; the aligned
   sp is usp minus 256 or 272; &table's slot is 120(s1), F's slot 144(s1); the static tables are at their both
   addresses (b2's Both/J6A/Callee6ia.v writes the same four); the image's length is the both one; the return path
   is + 0xcc0. Two register facts differ: the type is in s7 and count in s8 after the prologue (ASan: s8, s7), so
   KCb's two fields come from the other sources. *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table, the composition's context (J6A/Callee6ia.itable_run6a r3's
   premises as Section hypotheses, the walk's four callee / heap hypotheses), the post as POST3, and the facts that
   ride along every step: SA (the image's cells, the static tables' shadow, the state's shadow, lens, mem_inv), the heap
   (aheap_frame_a), fk_keep_out, the post's agree_out. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItFpA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItFpB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst Frame AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Rod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6ia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ItCovIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_21. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_22. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_23. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_24. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_25. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_25r.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Local Ltac nlia := Z.to_euclidean_division_equations; lia.
(* the twin's      (           ): nlia with a fast path. With the image-free numbers bundle NUMf / NUMr (It6a_25r) in
   the context, first nlia over that bundle alone; else, or when that fails, nlia over the whole context *)
Local Ltac nlia_k :=
  first [ solve [ match goal with NM : NUMf _ _ _ _ _ _ |- _ =>
                    clear - NM; unfold NUMf in NM; try unfold Callee6a.AM_STK in *; nlia end ]
        | solve [ match goal with NM : NUMr _ _ _ _ |- _ =>
                    clear - NM; unfold NUMr in NM; try unfold AFake_iface.FAKESZ, ITSTK_a, ITFR_a, Callee6a.AM_STK in *;
                    nlia end ]
        | nlia ].
(* lia with the same fast path; the plain lia (as before) as the fallback *)
Local Ltac lia_k :=
  first [ solve [ match goal with NM : NUMf _ _ _ _ _ _ |- _ =>
                    clear - NM; unfold NUMf in NM; try unfold Callee6a.AM_STK in *; nlia end ]
        | solve [ match goal with NM : NUMr _ _ _ _ |- _ =>
                    clear - NM; unfold NUMr in NM; try unfold AFake_iface.FAKESZ, ITSTK_a, ITFR_a, Callee6a.AM_STK in *;
                    nlia end ]
        | lia ].

Section Main.
Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate ->
                  list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : FrameHeapA.aheap_frame_a AHEAPa CI.

Context {L : ABase.alayout} {RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint}
        {st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate} {LB : list ABase.ablock}
        {M : word -> option byte} {R : bvmap 5 word} {ty : codetype}
        {S lo codes nx bits pb usp : Z} {ra : word} {lens tbl work : arr}.
Hypothesis Gpb : pb = S + 136 \/ pb = S + 140.
Hypothesis GS0 : 0 < S.
Hypothesis GS16 : S mod 16 = 0.
Hypothesis Gu0 : ATOP + 4096 + ITSTK_a <= usp.
Hypothesis Gu16 : usp mod 16 = 0.
Hypothesis GSu : S + 7176 <= usp - ITSTK_a.
Hypothesis Gak : amem_rng (usp - ITSTK_a) ITSTK_a.
Hypothesis Glb : forall b, In b LB -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b).
Hypothesis Gfk : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ).
Hypothesis GSb : exists b, In b LB /\ ABase.ab_addr b <= S /\ S + 7176 <= ABase.ab_addr b + ABase.ab_size b.
Hypothesis GSf : S + 7176 <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= S.
(* the rest of r3's premises the prologue reads *)
Hypothesis Gms : mapped M (usp - ITSTK_a) ITSTK_a.
Hypothesis GmS : mapped M S 7176.
Hypothesis GaS : amem_rng S 7176.
Hypothesis Gzk : stk_shz0 s6a_segs M usp ITSTK_a.
Hypothesis Gcl : cells s6a_segs M (S + 168) 2 2 320 (arr_get lens).
Hypothesis Gct : cells s6a_segs M (S + 1384) 4 4 1444 (arr_get tbl).
Hypothesis Gcw : cells s6a_segs M (S + 808) 2 2 288 (arr_get work).
Hypothesis Gcn : cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * nx).
Hypothesis Gcp : cell s6a_segs M pb 4 bits.
Hypothesis Gll : arr_len lens = 320.
Hypothesis Glt : arr_len tbl = 1444.
Hypothesis Glw : arr_len work = 288.
Hypothesis Gbl : forall i, 0 <= i < 320 -> 0 <= arr_get lens i < 65536.
Hypothesis Gbt : forall i, 0 <= i < 1444 -> 0 <= arr_get tbl i < 2 ^ 32.
Hypothesis Gbw : forall i, 0 <= i < 288 -> 0 <= arr_get work i < 65536.
Hypothesis Glo : 0 <= lo /\ lo + codes <= 320 /\ 0 <= codes <= 288.
Hypothesis GL15 : forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 15.
Hypothesis HMS : CalleeFk6a.asan_memset_run6aFk.
(* and the rest the return path and the post read *)
Hypothesis G1 : getr R 1 = ra.
Hypothesis GRET : ret_ok ra.
Hypothesis G2 : getr R 2 = zw usp.
Hypothesis GtyC : ty = CODES -> codes <= 19 /\ bits = 7 /\ (forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 7).
Hypothesis GtyD : ty = DISTS -> codes <= 32.
Hypothesis Gbits : 1 <= bits <= 15.
Hypothesis Gnx : 0 <= nx /\ nx + InftreesCoverage.it_room ty <= 1444.
Hypothesis Gwk : stk_shw s6a_segs M usp ITSTK_a.
Hypothesis HFR : fake_release_a AHEAPa.
(* the footprint (       , I6AF): the image, the fake region (afake_rng), the callees' stack and its shadow, the state
   and its shadow, the static tables' shadow *)
Hypothesis FpI : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Hypothesis FpK : AFake_iface.afake_rng L RNG.
Hypothesis FpU : rng RNG (usp - ITSTK_a) ITSTK_a.
Hypothesis FpUs : rng RNG ((usp - ITSTK_a) / 2 ^ 3 + 2147450880) (ITSTK_a / 8).
Hypothesis FpS : rng RNG S 7176.
Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
Hypothesis FpT : rng RNG (AddrAU.d_inflate_table__lbase / 2 ^ 3 + 2147450880) 44.   (*                11-15 lbase        named *)

Local Ltac mlia := nlia_k.

(** the post's write sets *)
Definition areas3 : franges := [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)].
Definition FO3 : franges := fake_out L ++ stk_out usp ITSTK_a ++ areas3.

(** the arithmetic every step uses *)
Lemma usp47 : usp <= 2 ^ 47.
Proof using Gak rc.
  pose proof (@ATOP_range rc). unfold ATOP_MIN, ATOP_MAX, ITSTK_a, ITFR_a, Callee6a.AM_STK in *.
  unfold amem_rng, SHB, HIGHMEM_LO in Gak. lia.
Qed.

Lemma S_win : AddrAU.img_hi <= S /\ (S + 7176 <= 0x7fff7000 \/ 0x10007fff8000 <= S) /\ S + 7176 <= ATOP.
Proof using GSb Glb.
  destruct GSb as (b & Hb & H1 & H2). specialize (Glb b Hb).
  pose proof (@ATOP_range rc). unfold ATOP_MIN, ATOP_MAX in *.
  unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Glb. lia.
Qed.

Lemma fake_win : AddrAU.img_hi <= ABase.al_fake L /\ ABase.al_fake L + AFake_iface.FAKESZ <= ATOP
  /\ (ABase.al_fake L + AFake_iface.FAKESZ <= 0x7fff7000 \/ 0x10007fff8000 <= ABase.al_fake L).
Proof using Gfk.
  pose proof (@ATOP_range rc). unfold ATOP_MIN, ATOP_MAX in *.
  unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Gfk. lia.
Qed.

(** SA: what every write of the walk leaves alone *)
Definition SA (m : word -> option byte) : Prop :=
  rt_cellsA m /\ rod6a_clear m
  /\ shz s6a_segs m AddrAU.d_inflate_table__lbase 62 /\ shz s6a_segs m AddrAU.d_inflate_table__lext 62 /\ shz0 s6a_segs m AddrAU.d_inflate_table__dbase 64 /\ shz0 s6a_segs m AddrAU.d_inflate_table__dext 64
  /\ shz0 s6a_segs m S 7176 /\ cells s6a_segs m (S + 168) 2 2 320 (arr_get lens)
  /\ Mem.mem_inv s6a_segs m.

(* a written byte: off the image, apart from the state's shadow, the tables' shadow and lens *)
Definition QA (x : Z) : Prop :=
  AddrAU.img_hi <= x /\ (x < S / 8 + SHB \/ S / 8 + SHB + 897 <= x)
  /\ (x < SHB + (addr! (AddrAU.d_inflate_table__lbase / 8)) \/ SHB + (addr! ((AddrAU.d_inflate_table__dext + 0x40) / 8)) <= x) /\ (x < S + 168 \/ S + 808 <= x).

Lemma SA_step : forall F m m', SA m -> agree_out F m m' -> (forall x, in_franges F x -> QA x) -> SA m'.
Proof using GS0 GS16 GSb Glb.
  intros F m m' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) AG HQ.
  assert (OI : offimg_fr F) by (intros x Hx; exact (proj1 (HQ x Hx))).
  assert (DJ : forall a n, (forall x, a <= x < a + n -> QA x -> False) -> disj_franges F a n)
    by (intros a n H x Hx Hin; exact (H x Hx (HQ x Hin))).
  assert (ES : shadow_of S = S / 8 + SHB) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (EN : Z.of_nat (nshz S 7176) = 897).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - GS0 GS16.
    rewrite Z2Nat.id by (nlia_k). nlia_k. }
  assert (T1 : shadow_of AddrAU.d_inflate_table__lbase = SHB + (addr! (AddrAU.d_inflate_table__lbase / 8)) /\ Z.of_nat (nshz AddrAU.d_inflate_table__lbase 62) = 8) by (split; vm_compute; reflexivity).
  assert (T2 : shadow_of AddrAU.d_inflate_table__lext = SHB + (addr! (AddrAU.d_inflate_table__lext / 8)) /\ Z.of_nat (nshz AddrAU.d_inflate_table__lext 62) = 8) by (split; vm_compute; reflexivity).
  assert (T3 : shadow_of AddrAU.d_inflate_table__dbase = SHB + (addr! (AddrAU.d_inflate_table__dbase / 8)) /\ Z.of_nat (nshz AddrAU.d_inflate_table__dbase 64) = 8) by (split; vm_compute; reflexivity).
  assert (T4 : shadow_of AddrAU.d_inflate_table__dext = SHB + (addr! (AddrAU.d_inflate_table__dext / 8)) /\ Z.of_nat (nshz AddrAU.d_inflate_table__dext 64) = 8) by (split; vm_compute; reflexivity).
  split; [eapply rt_cellsA_off; eassumption|].
  split; [eapply rod_off; eassumption|].
  split; [eapply shz_agree; [lia | lia | exact AG | | exact H3];
          apply DJ; intros x Hx (_ & _ & Q & _); destruct T1 as [E1 E2]; rewrite E1, E2 in Hx; clear - Hx Q; lia|].
  split; [eapply shz_agree; [lia | lia | exact AG | | exact H4];
          apply DJ; intros x Hx (_ & _ & Q & _); destruct T2 as [E1 E2]; rewrite E1, E2 in Hx; clear - Hx Q; lia|].
  split; [eapply shz0_agree; [exact AG | | exact H5];
          apply DJ; intros x Hx (_ & _ & Q & _); destruct T3 as [E1 E2]; rewrite E1, E2 in Hx; clear - Hx Q; lia|].
  split; [eapply shz0_agree; [exact AG | | exact H6];
          apply DJ; intros x Hx (_ & _ & Q & _); destruct T4 as [E1 E2]; rewrite E1, E2 in Hx; clear - Hx Q; lia|].
  split.
  { eapply shz0_agree; [exact AG | | exact H7]. apply DJ. intros x Hx (_ & Q & _).
    rewrite ES, EN in Hx. clear - Hx Q. lia. }
  split.
  { pose proof S_win as SW. pose proof (@ATOP_range rc) as HAT. unfold ATOP_MIN, ATOP_MAX in HAT.
    eapply cells_agree_out; [exact AG | | lia | lia | lia | exact H8]. apply DJ. intros x Hx (_ & _ & _ & Q).
    clear - Hx Q. lia. }
  eapply mem_inv_off; eassumption.
Qed.

(** the heap across a step whose writes are client ranges *)
Lemma heap_step : forall LB' F m m', AHEAPa L RNG st LB' m -> agree_out F m m' -> (forall x, m x <> None -> m' x <> None) ->
  Forall (fun p => AMalloc_iface.aclient_range CI LB' (ATOP + 4096) (fst p) (snd p)) F -> AHEAPa L RNG st LB' m'.
Proof using HFH.
  intros LB' F m m' H AG G FA.
  exact (HFH L RNG st LB' m m' (ivls F) H (munch_of_agree F m m' AG) (ShadowKitA.wmono_grow s6a_segs m m' G)
           (acr_ivls CI LB' F FA)).
Qed.

Lemma nshz_stk : Z.of_nat (nshz (usp - ITSTK_a) ITSTK_a) = 566.
Proof using Gu0 Gu16.
  unfold nshz, ITSTK_a, ITFR_a, Callee6a.AM_STK. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  pose proof Gu16 as H. pose proof Gu0 as H0. clear - H H0. pose proof (@ATOP_range rc). unfold ATOP_MIN in *.
  unfold ITSTK_a, ITFR_a, Callee6a.AM_STK in H0.
  rewrite Z2Nat.id by (nlia_k). nlia_k.
Qed.

Lemma FO3_of : forall x, in_franges (FOx (ABase.al_fake L) usp S pb) x -> in_franges FO3 x.
Proof using Gu0 Gu16.
  intros x Hx. unfold FO3, areas3, fake_out, stk_out. rewrite nshz_stk.
  rewrite !shadow_of_div. cbn [app in_franges FOx] in *. unfold AFake_iface.FAKESZ, ITSTK_a, ITFR_a, Callee6a.AM_STK.
  change (2 ^ 3) with 8. change (11571200 / 8) with 1446400. change (256 + 16 + 160 + 4096) with 4528. clear - Hx. lia.
Qed.

Local Notation s1 := (it_s1 usp).
Local Notation FKB2 F := (ABase.mkABlock (ABase.ABFake 2) F 256).

(** the fake path at +0x15c: what body_run takes, and what the return path and the post need *)
Record PF (m4 : word -> option byte) (R4 : bvmap 5 word) (F FL : Z) : Prop := MkPF {
  pf_KC : KCb s1 s1 pb S lo codes F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) R4;
  pf_r8 : getr R4 8 = zw usp;
  pf_r18 : getr R4 18 = zw F;
  pf_r26 : getr R4 26 = zw (F / 2 ^ 3 + 2147450880);
  pf_r3 : getr R4 3 = getr R 3;
  pf_r4 : getr R4 4 = getr R 4;
  pf_B : itb m4 S lo codes pb F s1 lens;
  pf_IM : ITMEM m4 S pb F s1 32768 m4 (itm_count_k lens lo 0) work tbl (S + 1384 + 4 * nx) bits (SV0 S F);
  pf_SA : SA m4;
  pf_sv : fcells s6a_segs (usp - 256) m4 (SAVEDi R);
  pf_heap : AHEAPa L RNG st (FKB2 F :: LB) m4;
  pf_ag : agree_out FO3 M m4;
  pf_fk : fk_keep_out areas3 LB M m4;
  pf_gr : forall x, M x <> None -> m4 x <> None;
  pf_stk : stk_shz0 s6a_segs m4 usp ITSTK_a;
  pf_num : NUMf usp s1 S (ABase.al_fake L) F FL;
  pf_Fw : ABase.ablk F (F + 256);
  pf_apart : forall a, (F <= a < F + 256 \/ a = FL) -> ~ ABase.in_block LB a;
  pf_cfl : cell s6a_segs m4 (F + 248) 8 FL;
  pf_wfl : Mem.wr_at s6a_segs m4 FL 1;
  pf_wF : Mem.wr_at s6a_segs m4 F 256;
  pf_shw : shw s6a_segs m4 F 256
}.

(** keeping facts across a step from the written ranges' positions *)
Lemma cells_keep : forall F m m' P sd w n f, cells s6a_segs m P sd w n f -> agree_out F m m' ->
  (forall x, in_franges F x -> x < P \/ P + sd * n <= x) -> Z.of_nat w <= sd -> 0 <= P -> P + sd * n <= 2 ^ 64 ->
  cells s6a_segs m' P sd w n f.
Proof using. intros F m m' P sd w n f H AG HF Hw H0 H1. eapply cells_agree_out; [exact AG | | exact Hw | exact H0 | exact H1 | exact H].
  intros x Hx Hin. specialize (HF x Hin). lia. Qed.

Lemma cell_keep : forall F m m' a w v, cell s6a_segs m a w v -> agree_out F m m' ->
  (forall x, in_franges F x -> x < a \/ a + Z.of_nat w <= x) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs m' a w v.
Proof using. intros F m m' a w v H AG HF H0 H1. eapply cell_agree_out; [exact AG | | exact H0 | exact H1 | exact H].
  intros x Hx Hin. specialize (HF x Hin). lia. Qed.

Lemma fcells_keep : forall F m m' sp l a0 a1, fcells s6a_segs sp m l -> agree_out F m m' ->
  (forall e, In e l -> let '(o, w, _) := e in a0 <= sp + o /\ sp + o + Z.of_nat w <= a1) ->
  (forall x, in_franges F x -> x < a0 \/ a1 <= x) -> 0 <= a0 -> a1 <= 2 ^ 64 -> fcells s6a_segs sp m' l.
Proof using.
  intros F m m' sp l a0 a1 H AG Hl HF H0 H1. unfold fcells in *. rewrite Forall_forall in *.
  intros [[o w] v] Hin. specialize (H _ Hin). specialize (Hl _ Hin). cbv beta iota in *.
  eapply cell_keep; [exact H | exact AG | | lia | lia]. intros x Hx. specialize (HF x Hx). lia.
Qed.

Lemma SAVEDi_rng : forall regs0 e, In e (SAVEDi regs0) -> let '(o, w, _) := e in 152 <= o /\ o + Z.of_nat w <= 256.
Proof using rc. intros regs0 e He. unfold SAVEDi in He. cbv beta zeta in He. repeat (destruct He as [<-|He]; [cbn; lia|]). destruct He. Qed.

Lemma shz0_keep : forall F m m' P len, shz0 s6a_segs m P len -> agree_out F m m' ->
  (forall x, in_franges F x -> x < shadow_of P \/ shadow_of P + Z.of_nat (nshz P len) <= x) -> shz0 s6a_segs m' P len.
Proof using. intros F m m' P len H AG HF. eapply shz0_agree; [exact AG | | exact H]. intros x Hx Hin. specialize (HF x Hin). lia. Qed.

Lemma nshz8 : forall P len, 0 <= P -> P mod 8 = 0 -> 0 < len -> len mod 8 = 0 -> Z.of_nat (nshz P len) = len / 8.
Proof using S usp.
  intros P len H0 H8 H1 H2. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (nlia_k). nlia_k.
Qed.

(* the stack window's shadow is not the live blocks' footprint *)
Lemma not_lbkeep_stkshadow : forall x b0, lb_ablk LB -> ATOP + 8 <= b0 -> b0 mod 8 = 0 ->
  b0 / 8 + 2147450880 <= x < 2 ^ 44 + 2147450880 -> ~ lbkeep LB x.
Proof using S usp.
  intros x b0 LK H1 H8 Hx.
  replace x with (shadow_of (8 * (x - 2147450880))).
  - apply not_lbkeep_shadow_hi; [exact LK | nlia_k].
  - rewrite shadow_of_div. change (2 ^ 3) with 8. nlia_k.
Qed.

Lemma lb_ablk_LB : lb_ablk LB.
Proof using Glb. exact Glb. Qed.

Lemma Epc15 : zw IT_MSRET = ((waddr! (AddrAU.f_inflate_table + 0x15c)) : word).
Proof using. apply bv_eq. vm_compute. reflexivity. Qed.

(* stack_malloc's and __asan_memset's write lists, normalized *)
Lemma W2_norm : forall x, s1 mod 32 = 0 -> 4096 <= s1 -> in_franges (fake_out L ++ stk_out s1 SM_STK) x ->
  in_franges [(ABase.al_fake L, 11571200); (ABase.al_fake L / 8 + 2147450880, 1446400); (s1 - 4096, 4096);
              ((s1 - 4096) / 8 + 2147450880, 512)] x.
Proof using S.
  intros x H32 H0 Hx. unfold fake_out, stk_out, SM_STK in Hx. rewrite (nshz8 (s1 - 4096) 4096) in Hx by (nlia_k).
  rewrite !shadow_of_div in Hx. cbn [app in_franges] in *. unfold AFake_iface.FAKESZ in Hx.
  change (2 ^ 3) with 8 in Hx. change (11571200 / 8) with 1446400 in Hx. change (4096 / 8) with 512 in Hx. clear - Hx. lia.
Qed.

Lemma W4_norm : forall F x, s1 mod 32 = 0 -> 4096 <= s1 -> in_franges ((F + 32, 32) :: stk_out s1 Callee6a.AM_STK) x ->
  in_franges [(F + 32, 32); (s1 - 4096, 4096); ((s1 - 4096) / 8 + 2147450880, 512)] x.
Proof using S.
  intros F x H32 H0 Hx. unfold stk_out, Callee6a.AM_STK in Hx. rewrite (nshz8 (s1 - 4096) 4096) in Hx by (nlia_k).
  rewrite !shadow_of_div in Hx. cbn [app in_franges] in *. change (2 ^ 3) with 8 in Hx. change (4096 / 8) with 512 in Hx.
  clear - Hx. lia.
Qed.

Local Ltac klia := nlia_k.
Local Ltac s4 QS AG1 AG2 AG3 AG4 S1 S2 S3 S4 H :=
  eapply (QS _ _ _ AG4 S4); [eapply (QS _ _ _ AG3 S3); [eapply (QS _ _ _ AG2 S2); [eapply (QS _ _ _ AG1 S1); [exact H|..]|..]|..]|..];
  lia.
Local Ltac c4 QC AG1 AG2 AG3 AG4 S1 S2 S3 S4 H :=
  eapply (QC _ _ _ AG4 S4); [eapply (QC _ _ _ AG3 S3); [eapply (QC _ _ _ AG2 S2); [eapply (QC _ _ _ AG1 S1); [exact H|..]|..]|..]|..];
  destruct Gpb; cbn; lia.

(** IT_SMRET -> +0x15c on the fake path: the setup (blk_SUf) and __asan_memset(count, 0, 32) *)
Lemma pre_fake : forall R1 m1 R2 m2 F FL,
  getr R1 8 = zw usp -> getr R1 9 = zw s1 -> getr R1 19 = zw pb -> getr R1 20 = zw SHB ->
  getr R1 21 = zw (S + 808) -> getr R1 22 = zw (S + 168 + 2 * lo) -> getr R1 23 = zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) ->
  getr R1 25 = zw codes -> getr R1 3 = getr R 3 -> getr R1 4 = getr R 4 ->
  agree_out [(usp - ITSTK_a, ITSTK_a)] M m1 -> (forall x, M x <> None -> m1 x <> None) ->
  fcells s6a_segs (usp - 256) m1 (SAVEDi R) -> cell s6a_segs m1 (s1 + 120) 8 (S + 160) ->
  getr R2 10 = zw F -> getr R2 2 = zw s1 -> (forall r, reg_in r sm_clob = false -> getr R2 r = getr R1 r) ->
  agree_out (fake_out L ++ stk_out s1 SM_STK) m1 m2 -> fk_keep LB m1 m2 -> (forall x, m1 x <> None -> m2 x <> None) ->
  stk_shz0 s6a_segs m2 s1 SM_STK -> Mem.mem_inv s6a_segs m2 -> SA M ->
  NUMf usp s1 S (ABase.al_fake L) F FL -> ABase.ablk F (F + 256) -> AHEAPa L RNG st (FKB2 F :: LB) m2 ->
  shw s6a_segs m2 F 256 -> Mem.wr_at s6a_segs m2 F 256 -> cell s6a_segs m2 (F + 248) 8 FL ->
  (forall a, (F <= a < F + 256 \/ a = FL) -> ~ ABase.in_block LB a) -> Mem.wr_at s6a_segs m2 FL 1 ->
  exists R4 m4, mstepsF s6a_segs RNG (mkst R2 (zw IT_SMRET) m2 s6a_rom)
                               (mkst R4 ((waddr! (AddrAU.f_inflate_table + 0x15c)) : word) m4 s6a_rom)
    /\ PF m4 R4 F FL.
Proof using FpI FpK FpU GL15 GS0 GS16 GSb GaS Gak Gbl Gbt Gbw Gcl Gcn Gcp Gct Gcw Glb Glo Glt Glw GmS Gms Gpb Gu0 Gu16 Gzk HFH HMS.
  intros R1 m1 R2 m2 F FL K8 K9 K19 K20 K21 K22 K24 K25 K3 K4 AG1 GR1 SV1 C88
         J10 J2 Jfr AG2 FK2 GR2 SZ2 MI2 SA0 NUM HFw HP2 SH2 WF2 CFL HAp WFL2.
  pose proof NUM as N. unfold NUMf in N.
  destruct N as (HAT & U0 & U47 & U16 & Hs1b & Hs132 & S0 & S16 & SU & SI & SA_ & AI & AA & F0 & F64 & FP1 & FP2 & FL12 & _ & _ & _).
  assert (EIT : ITSTK_a = 4528) by reflexivity.
  assert (Hs1' : ATOP + 4096 <= s1 - 4096 /\ s1 + 256 <= 2 ^ 47 /\ s1 mod 32 = 0) by lia.
  assert (H9' : getr R2 9 = zw s1) by (rewrite (Jfr 9%bv) by reflexivity; exact K9).
  assert (H20' : getr R2 20 = zw SHB) by (rewrite (Jfr 20%bv) by reflexivity; exact K20).
  assert (FI : AddrAU.img_hi <= F) by lia.
  pose proof (wr_at_mapped m2 F 256 WF2 FI) as MF2.
  assert (ESF : shadow_of F = F / 2 ^ 3 + 2147450880) by apply shadow_of_div.
  assert (EN256 : Z.of_nat (nshz F 256) = 32) by (rewrite nshz8 by klia; reflexivity).
  assert (FD : 0 <= F / 2 ^ 3 <= 2 ^ 44) by (change (2 ^ 3) with 8; klia).
  assert (SH2' : Mem.wr_at s6a_segs m2 (F / 2 ^ 3 + 2147450880) 32) by (unfold shw in SH2; rewrite ESF, EN256 in SH2; exact SH2).
  pose proof (wr_at_mapped m2 _ 32 SH2' ltac:(lia_k)) as MSh2.
  assert (MS2 : forall x : word, usp - 4528 <= bv_unsigned x < usp -> m2 x <> None)
    by (intros x Hx; apply GR2, GR1, Gms; rewrite EIT; lia).
  (* the setup *)
  destruct (blk_SUf (s1:=s1) Hs1' R2 m2 F J2 H9' J10 H20' F0 F64 ltac:(lia_k)
              (fun x Hx => MF2 x ltac:(lia_k)) (fun x Hx => MSh2 x ltac:(lia_k)) (fun x Hx => MS2 x ltac:(lia_k))
              (win_in RNG _ _ s1 256 FpU ltac:(rewrite EIT; lia) ltac:(rewrite EIT; lia))
              (fk_in RNG L F 24 FpK ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(unfold AFake_iface.FAKESZ in *; lia))
              (fk_sh RNG L F 20 FpK ltac:(unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Gfk; lia)
                 ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(lia_k)))
    as (R3 & m3 & Ms3 & A1 & A2 & A10 & A11 & A12 & A18 & A23 & A26 & A27 & Afr & AG3 & GR3 & C112 & Z32 & Z96).
  (* the ranges of the four steps *)
  pose proof (fun x (Hx : in_franges [(usp - ITSTK_a, ITSTK_a)] x) =>
                rngW1 usp s1 S (ABase.al_fake L) F FL pb x NUM ltac:(rewrite EIT in Hx; exact Hx)) as Q1.
  pose proof (fun x Hx => rngW2 usp s1 S (ABase.al_fake L) F FL pb x NUM (W2_norm x Hs132 ltac:(lia_k) Hx)) as Q2.
  pose proof (fun x Hx => rngW3 usp s1 S (ABase.al_fake L) F FL pb x NUM Hx) as Q3.
  (* SA through m3 *)
  assert (SA1 : SA m1) by (eapply SA_step; [exact SA0 | exact AG1 | intros x Hx; exact (proj1 (Q1 x Hx))]).
  assert (SA2 : SA m2) by (eapply SA_step; [exact SA1 | exact AG2 | intros x Hx; exact (proj1 (Q2 x Hx))]).
  assert (SA3 : SA m3) by (eapply SA_step; [exact SA2 | exact AG3 | intros x Hx; exact (proj1 (Q3 x Hx))]).
  (* the memset call *)
  assert (SZ3 : stk_shz0 s6a_segs m3 s1 Callee6a.AM_STK).
  { unfold stk_shz0, SM_STK in *. change Callee6a.AM_STK with 4096. eapply shz0_keep; [exact SZ2 | exact AG3 |].
    rewrite nshz8 by klia. rewrite shadow_of_div. intros x Hx. destruct (Q3 x Hx) as (_ & _ & _ & _ & P & _).
    change (2 ^ 3) with 8. clear - P Hs1b Hs132 U47. klia. }
  assert (SHW3 : shw s6a_segs m3 F 256) by (unfold shw in *; eapply wr_at_grow; [exact SH2 | rewrite ESF; lia | exact GR3]).
  assert (RT3 : rt_cellsA m3) by exact (proj1 SA3).
  assert (MI3 : Mem.mem_inv s6a_segs m3) by exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SA3)))))))).
  assert (RO : ret_ok (zw IT_MSRET)) by (apply ret_ok_even; unfold IT_MSRET; rewrite u_zw_small by lia; reflexivity).
  assert (MSP : 0 < 32 -> shz s6a_segs m3 (F + 32) 32 /\ Callee6a.asan_win m3 (F + 32) 32).
  { intros _. split; [apply shz0_shz; [lia | lia | exact Z32]|]. unfold Callee6a.asan_win.
    split; [unfold amem_rng, SHB, HIGHMEM_LO; unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in HFw; lia|].
    split; [lia|]. exists F, (F + 256). split; [klia|]. split; [klia|]. split; [lia|]. split; [lia|].
    replace (F + 256 - F) with 256 by lia. exact SHW3. }
  assert (MM3 : mapped m3 (F + 32) 32) by (intros x Hx; apply GR3, MF2; lia).
  assert (MW3 : mapped m3 (s1 - Callee6a.AM_STK) Callee6a.AM_STK)
    by (intros x Hx; unfold Callee6a.AM_STK in Hx; apply GR3, GR2, GR1, Gms; rewrite EIT; lia).
  assert (HL3 : HIGHMEM_LO <= s1 - Callee6a.AM_STK) by (unfold HIGHMEM_LO, Callee6a.AM_STK; lia).
  assert (DS3 : F + 32 + 32 <= s1 - Callee6a.AM_STK \/ s1 <= F + 32) by (left; unfold Callee6a.AM_STK; lia).
  (* the twin's       HMS's compound premises one per goal, HMo cleared in each *)
  pose proof (HMS RNG m3 R3 (F + 32) 0 32 (zw IT_MSRET) s1 ltac:(lia_k) ltac:(lia_k) ltac:(lia_k) ltac:(lia_k) MM3 MSP RT3 MI3 HL3 ltac:(lia_k) SZ3 MW3 DS3 RO A1 A2 A10 A11 A12 FpI) as HMo.
  match type of HMo with ?P -> _ => assert (HMp : P) end.
  { clear HMo. exact (win_in RNG _ _ (s1 - Callee6a.AM_STK) Callee6a.AM_STK FpU ltac:(rewrite EIT; unfold Callee6a.AM_STK; lia) ltac:(rewrite EIT; unfold Callee6a.AM_STK; lia)). }
  specialize (HMo HMp). clear HMp.
  match type of HMo with ?P -> _ => assert (HMp : P) end.
  { clear HMo. exact (fk_in RNG L (F + 32) 32 FpK ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(unfold AFake_iface.FAKESZ in *; lia)). }
  specialize (HMo HMp). clear HMp.
  match type of HMo with ?P -> _ => assert (HMp : P) end.
  { clear HMo. intros _. refine (win_shad_of RNG _ _ (F + 32) 32 (fk_shwin RNG L FpK) _ _ _ _ _).
    - unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Gfk; lia.
    - pose proof (al_fake_mod L); Z.div_mod_to_equations; lia.
    - reflexivity.
    - pose proof (al_fake_mod L); Z.div_mod_to_equations; lia.
    - unfold AFake_iface.FAKESZ in *; Z.div_mod_to_equations; lia. }
  specialize (HMo HMp). clear HMp.
  destruct HMo as (R4 & m4 & Ms4 & B10 & B2 & Bfr & Bfill & AG4 & Bstk & GR4 & Bmi).
  pose proof (fun x Hx => rngW4 usp s1 S (ABase.al_fake L) F FL pb x NUM (W4_norm F x Hs132 ltac:(lia_k) Hx)) as Q4.
  assert (SA4 : SA m4) by (eapply SA_step; [exact SA3 | exact AG4 | intros x Hx; exact (proj1 (Q4 x Hx))]).
  exists R4, m4. split.
  { eapply mstepsF_trans; [exact Ms3|]. rewrite <- Epc15. exact Ms4. }
  (* registers *)
  assert (KK : forall k : reg, reg_in k Callee6a.asan_mem_clob = false -> reg_in k su_clob = false ->
                 reg_in k sm_clob = false -> getr R4 k = getr R1 k).
  { intros k E1 E2 E3. rewrite (Bfr k E1), (Afr k E2), (Jfr k E3). reflexivity. }
  (* the state's cells, untouched up to m4 *)
  assert (QS : forall F' m m', agree_out F' m m' -> (forall x, in_franges F' x -> x < S \/ S + 7176 <= x) ->
             forall P sd w n f, cells s6a_segs m P sd w n f -> S <= P -> P + sd * n <= S + 7176 -> Z.of_nat w <= sd ->
             cells s6a_segs m' P sd w n f).
  { intros F' m m' AG HF P sd w n f H H1 H2 H3. eapply cells_keep; [exact H | exact AG | | exact H3 | lia | lia].
    intros x Hx. specialize (HF x Hx). lia. }
  assert (QC : forall F' m m', agree_out F' m m' -> (forall x, in_franges F' x -> x < S \/ S + 7176 <= x) ->
             forall a w v, cell s6a_segs m a w v -> S <= a -> a + Z.of_nat w <= S + 7176 -> cell s6a_segs m' a w v).
  { intros F' m m' AG HF a w v H H1 H2. eapply cell_keep; [exact H | exact AG | | lia | lia].
    intros x Hx. specialize (HF x Hx). lia. }
  assert (S1 : forall x, in_franges [(usp - ITSTK_a, ITSTK_a)] x -> x < S \/ S + 7176 <= x) by (intros x Hx; exact (proj1 (proj2 (Q1 x Hx)))).
  assert (S2 : forall x, in_franges (fake_out L ++ stk_out s1 SM_STK) x -> x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q2 x Hx))))).
  assert (S3 : forall x, in_franges [(s1 + 144, 8); (F, 24); (F / 2 ^ 3 + 2147450880, 20)] x -> x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q3 x Hx))))).
  assert (S4 : forall x, in_franges ((F + 32, 32) :: stk_out s1 Callee6a.AM_STK) x -> x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q4 x Hx))))).
  assert (CL4 : cells s6a_segs m4 (S + 168) 2 2 320 (arr_get lens)) by (s4 QS AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gcl).
  assert (CW4 : cells s6a_segs m4 (S + 808) 2 2 288 (arr_get work)) by (s4 QS AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gcw).
  assert (CT4 : cells s6a_segs m4 (S + 1384) 4 4 1444 (arr_get tbl)) by (s4 QS AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gct).
  assert (CN4 : cell s6a_segs m4 (S + 160) 8 (S + 1384 + 4 * nx)) by (c4 QC AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gcn).
  assert (CP4 : cell s6a_segs m4 pb 4 bits) by (c4 QC AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gcp).
  (* the frame slots *)
  assert (C88' : cell s6a_segs m4 (s1 + 120) 8 (S + 160)).
  { eapply cell_keep; [eapply cell_keep; [eapply cell_keep; [exact C88 | exact AG2 | | lia | lia] | exact AG3 | | lia | lia]
                      | exact AG4 | | lia | lia]; intros x Hx; cbn.
    - destruct (Q2 x Hx) as (_ & _ & _ & _ & _ & P). lia.
    - destruct (Q3 x Hx) as (_ & _ & _ & _ & _ & P & _). lia.
    - destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & P & _). lia. }
  assert (C112' : cell s6a_segs m4 (s1 + 144) 8 F).
  { eapply cell_keep; [exact C112 | exact AG4 | | lia | lia]. intros x Hx. cbn.
    destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & _ & P & _). lia. }
  (* the count cells: memset's zeros *)
  assert (CC4 : cells s6a_segs m4 (F + 32) 2 2 16 (arr_get (itm_count_k lens lo 0))).
  { intros i Hi. rewrite itm_count_k_0 by lia. rewrite it_zero_count_spec.
    apply (cells0_of_filled m4 (F + 32) 16); [replace (F + 32 + 2 * 16) with (F + 32 + 32) by lia; exact Bfill | lia | lia | lia | exact Hi]. }
  constructor.
  - (* KC *)
    unfold KCb. repeat split.
    + exact B2.
    + rewrite KK by reflexivity. exact K9.
    + rewrite KK by reflexivity. exact K19.
    + rewrite KK by reflexivity. exact K20.
    + rewrite KK by reflexivity. exact K21.
    + rewrite KK by reflexivity. exact K22.
    + rewrite KK by reflexivity. exact K24.
    + rewrite (Bfr 24%bv) by reflexivity. exact A23.
    + rewrite KK by reflexivity. exact K25.
    + rewrite (Bfr 27%bv) by reflexivity. exact A27.
  - rewrite KK by reflexivity. exact K8.
  - rewrite (Bfr 18%bv) by reflexivity. exact A18.
  - rewrite (Bfr 26%bv) by reflexivity. exact A26.
  - rewrite KK by reflexivity. exact K3.
  - rewrite KK by reflexivity. exact K4.
  - (* itb *)
    pose proof S_win as (SW1 & SW2 & SW3).
    assert (ES : shadow_of (F + 32) = F / 2 ^ 3 + 2147450884 /\ shadow_of (F + 96) = F / 2 ^ 3 + 2147450892).
    { rewrite !shadow_of_div. change (2 ^ 3) with 8. clear - F64 F0. split; klia. }
    constructor.
    + clear - S0 S16 SU U47. lia.
    + clear - F0 F64 FP2 AA HAT. klia.
    + clear - Hs1b Hs132 U47 U0 HAT. lia.
    + exact Gpb.
    + exact Glo.
    + clear - NUM. unfold NUMf in NUM. lia.
    + lia.
    + lia.
    + exact GaS.
    + unfold amem_rng, SHB, HIGHMEM_LO. unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in HFw. lia.
    + unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite EIT in Gak. lia.
    + exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SA4))))))).
    + eapply shz0_keep; [exact Z32 | exact AG4 |]. rewrite (proj1 ES), nshz8 by klia. intros x Hx.
      destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & _ & _ & _ & P & _). change (32 / 8) with 4. change (2 ^ 3) with 8. lia.
    + eapply shz0_keep; [exact Z96 | exact AG4 |]. rewrite (proj2 ES), nshz8 by klia. intros x Hx.
      destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P). change (32 / 8) with 4. change (2 ^ 3) with 8. lia.
    + intros x Hx. apply GR4, GR3, GR2, GR1, GmS, Hx.
    + intros x Hx. apply GR4, GR3, MF2. lia.
    + intros x Hx. apply GR4, GR3, GR2, GR1, Gms. rewrite EIT. lia.
    + exact CL4.
    + exact Gbl.
    + exact GL15.
  - (* IM *)
    unfold ITMEM. split; [apply agree_out_refl|]. split; [intros x Hx; exact Hx|].
    split; [exact CW4|]. split; [exact Glw|]. split; [exact Gbw|].
    split; [exact CT4|]. split; [exact Glt|]. split; [exact Gbt|].
    split; [exact CC4|]. split; [apply itm_count_k_len|].
    split; [intros i Hi; rewrite itm_count_k_0 by lia; rewrite it_zero_count_spec; lia|].
    split; [exact CN4|]. split; [exact CP4|].
    unfold SV0. apply fcells_cons; [exact C88'|]. apply fcells_cons; [exact C112'|]. apply fcells_nil.
  - exact SA4.
  - (* the save area *)
    eapply (fcells_keep _ _ _ _ _ (usp - 104) usp);
      [eapply (fcells_keep _ _ _ _ _ (usp - 104) usp);
         [eapply (fcells_keep _ _ _ _ _ (usp - 104) usp); [exact SV1 | exact AG2 | | | lia | lia]
         | exact AG3 | | | lia | lia]
      | exact AG4 | | | lia | lia].
    all: try (intros e He; pose proof (SAVEDi_rng R e He) as Hr; destruct e as [[o w] v]; cbv beta iota in *; split; lia).
    + intros x Hx. exact (proj1 (proj2 (Q2 x Hx))).
    + intros x Hx. exact (proj1 (proj2 (Q3 x Hx))).
    + intros x Hx. exact (proj1 (proj2 (Q4 x Hx))).
  - (* the heap *)
    eapply heap_step; [eapply heap_step; [exact HP2 | exact AG3 | exact GR3 |] | exact AG4 | exact GR4 |].
    + constructor; [|constructor; [|constructor; [|constructor] ] ]; cbn [fst snd].
      * apply acr_app; lia.
      * eapply acr_fake; [left; reflexivity | lia | lia].
      * rewrite <- ESF. eapply acr_fake_shadow; [left; reflexivity | klia | lia | lia].
    + unfold stk_out. constructor; [|constructor; [|constructor; [|constructor] ] ]; cbn [fst snd].
      * eapply acr_fake; [left; reflexivity | lia | lia].
      * apply acr_app; unfold Callee6a.AM_STK; lia.
      * rewrite (nshz8 (s1 - Callee6a.AM_STK) Callee6a.AM_STK) by (unfold Callee6a.AM_STK; klia).
        apply acr_app_shadow; unfold Callee6a.AM_STK; [lia | klia | change (4096 / 8) with 512; lia].
  - (* the post's write set *)
    eapply agree_out_trans; [eapply agree_out_trans; [eapply agree_out_trans; [|] |] |].
    + eapply agree_out_weaken; [exact AG1 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (Q1 x Hx))))].
    + eapply agree_out_weaken; [exact AG2 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q2 x Hx)))))].
    + eapply agree_out_weaken; [exact AG3 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q3 x Hx)))))].
    + eapply agree_out_weaken; [exact AG4 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q4 x Hx)))))].
  - (* fk_keep_out *)
    eapply fk_out_trans; [eapply fk_out_trans; [eapply fk_out_trans; [|] |] |].
    + eapply fk_out_agree; [exact AG1|]. intros x _ Hx _. cbn [in_franges] in Hx. apply not_lbkeep_hi; [exact Glb | lia].
    + apply fk_out_keep. exact FK2.
    + eapply fk_out_agree; [exact AG3|]. intros x _ Hx _. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[] ] ] ].
      * apply not_lbkeep_hi; [exact Glb | lia].
      * eapply not_lbkeep_win; [exact Glb | exact HFw | lia | apply HAp; lia].
      * eapply not_lbkeep_win_shadow; [exact Glb | exact HFw | klia | lia | intros a Ha; apply HAp; left; exact Ha | rewrite ESF; change (256 / 8) with 32; lia].
    + eapply fk_out_agree; [exact AG4|]. intros x _ Hx _. apply W4_norm in Hx; [|exact Hs132|lia]. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[] ] ] ].
      * eapply not_lbkeep_win; [exact Glb | exact HFw | lia | apply HAp; lia].
      * apply not_lbkeep_hi; [exact Glb | lia].
      * apply (not_lbkeep_stkshadow x (s1 - 4096)); [exact Glb | lia | klia | klia].
  - intros x Hx. apply GR4, GR3, GR2, GR1, Hx.
  - (* the stack window's shadow *)
    assert (PA : shz0 s6a_segs m4 (usp - 4528) (s1 - 4096 - (usp - 4528))).
    { assert (PA0 : shz0 s6a_segs M (usp - 4528) (s1 - 4096 - (usp - 4528))).
      { unfold stk_shz0 in Gzk. rewrite EIT in Gzk.
        apply (ShadowKitA.shz0_sub s6a_segs M (usp - 4528) 4528); [lia | lia | lia | lia | lia | exact Gzk]. }
      assert (EA : shadow_of (usp - 4528) = (usp - 4528) / 8 + 2147450880
                   /\ Z.of_nat (nshz (usp - 4528) (s1 - 4096 - (usp - 4528))) = (s1 - 4096 - (usp - 4528)) / 8).
      { rewrite shadow_of_div. change (2 ^ 3) with 8. split; [reflexivity | apply nshz8; klia]. }
      eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [exact PA0 | exact AG1 |] | exact AG2 |] | exact AG3 |] | exact AG4 |];
        rewrite (proj1 EA), (proj2 EA); intros x Hx.
      - destruct (Q1 x Hx) as (_ & _ & _ & P). clear - P Hs1b Hs132 U16. klia.
      - destruct (Q2 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. klia.
      - destruct (Q3 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. klia.
      - destruct (Q4 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. klia. }
    assert (PC : shz0 s6a_segs m4 s1 (usp - s1)).
    { assert (PC0 : shz0 s6a_segs M s1 (usp - s1)).
      { unfold stk_shz0 in Gzk. rewrite EIT in Gzk.
        apply (ShadowKitA.shz0_sub s6a_segs M (usp - 4528) 4528); [lia | lia | lia | lia | lia | exact Gzk]. }
      assert (EC : shadow_of s1 = s1 / 8 + 2147450880 /\ Z.of_nat (nshz s1 (usp - s1)) = (usp - s1) / 8).
      { rewrite shadow_of_div. change (2 ^ 3) with 8. split; [reflexivity | apply nshz8; klia]. }
      eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [exact PC0 | exact AG1 |] | exact AG2 |] | exact AG3 |] | exact AG4 |];
        rewrite (proj1 EC), (proj2 EC); intros x Hx.
      - destruct (Q1 x Hx) as (_ & _ & _ & P). clear - P Hs1b Hs132 U16. klia.
      - destruct (Q2 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. klia.
      - destruct (Q3 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. klia.
      - destruct (Q4 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. klia. }
    assert (PB : shz0 s6a_segs m4 (s1 - 4096) 4096) by (unfold stk_shz0, Callee6a.AM_STK in Bstk; exact Bstk).
    unfold stk_shz0. rewrite EIT.
    assert (E1 : shz0 s6a_segs m4 (usp - 4528) (s1 - 4096 - (usp - 4528) + 4096)).
    { apply ShadowKitA.shz0_app; [lia | lia | lia | klia | klia | lia | exact PA |].
      replace (usp - 4528 + (s1 - 4096 - (usp - 4528))) with (s1 - 4096) by lia. exact PB. }
    replace 4528 with (s1 - 4096 - (usp - 4528) + 4096 + (usp - s1)) at 2 by lia.
    apply ShadowKitA.shz0_app; [lia | lia | lia | klia | klia | lia | exact E1 |].
    replace (usp - 4528 + (s1 - 4096 - (usp - 4528) + 4096)) with s1 by lia. exact PC.
  - exact NUM.
  - exact HFw.
  - exact HAp.
  - (* the flag's address *)
    eapply cell_keep; [eapply cell_keep; [exact CFL | exact AG3 | | lia | lia] | exact AG4 | | lia | lia]; intros x Hx; cbn.
    + destruct (Q3 x Hx) as (_ & _ & _ & _ & _ & _ & P). lia.
    + destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & _ & _ & P & _). lia.
  - eapply wr_at_grow; [eapply wr_at_grow; [exact WFL2 | lia | exact GR3] | lia | exact GR4].
  - eapply wr_at_grow; [eapply wr_at_grow; [exact WF2 | lia | exact GR3] | lia | exact GR4].
  - unfold shw in *. eapply wr_at_grow; [exact SHW3 | rewrite ESF; lia | exact GR4].
Qed.

Local Notation rr := (inflate_table ty lens lo codes tbl nx bits work).

(** itable_run6a r3's post *)
Definition POST3 (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
  getr R' 10 = zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret rr) /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret rr = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret rr = 1 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret rr = -1)
  /\ getr R' 2 = zw usp
  /\ (forall rg : reg, reg_in rg it_clob_a = false -> getr R' rg = getr R rg)
  /\ cells s6a_segs M' (S + 168) 2 2 320 (arr_get lens)
  /\ cells s6a_segs M' (S + 1384) 4 4 1444 (arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl rr))
  /\ cells s6a_segs M' (S + 808) 2 2 288 (arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work rr))
  /\ cell s6a_segs M' (S + 160) 8 (S + 1384 + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table rr) /\ cell s6a_segs M' pb 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits rr)
  /\ arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl rr) = 1444 /\ arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work rr) = 288
  /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl rr) i < 2 ^ 32)
  /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work rr) i < 65536)
  /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret rr = 0 -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits rr <= 15 /\ nx + 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table rr <= nx + InftreesCoverage.it_room ty)
  /\ (forall x : word, M x <> None -> M' x <> None)
  /\ agree_out (fake_out L ++ stk_out usp ITSTK_a ++ [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)]) M M'
  /\ fk_keep_out [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] LB M M'
  /\ AHEAPa L RNG st LB M' /\ rt_cellsA M'
  /\ Mem.mem_inv s6a_segs M'
  /\ shz0 s6a_segs M' S 7176 /\ stk_shz0 s6a_segs M' usp ITSTK_a /\ stk_shw s6a_segs M' usp ITSTK_a
  /\ shz s6a_segs M' AddrAU.d_inflate_table__lbase 62 /\ shz s6a_segs M' AddrAU.d_inflate_table__lext 62 /\ shz0 s6a_segs M' AddrAU.d_inflate_table__dbase 64
  /\ shz0 s6a_segs M' AddrAU.d_inflate_table__dext 64.

(* the model's facts at a 0 return *)
Lemma ret0_facts : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret rr = 0 ->
  1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits rr <= 15 /\ nx + 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table rr <= nx + InftreesCoverage.it_room ty.
Proof using GL15 Gbits Gbl Glo Glt Glw Gnx GtyC GtyD.
  intros H0. destruct Glo as (L0 & L1 & L2).
  destruct (ItCovIface.it_shape ty lens lo codes tbl nx bits work L2
              ltac:(intros s Hs; split; [pose proof (Gbl (lo + s) ltac:(lia_k)); lia | apply GL15; lia])
              GtyC GtyD Gbits (proj1 Gnx) ltac:(rewrite Glt; exact (proj2 Gnx)) ltac:(rewrite Glw; lia) H0)
    as (B1 & _ & B2 & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table. split; [exact B1|].
  pose proof (Z.pow_le_mono_r 2 1 (snd (fst rr)) ltac:(lia_k) ltac:(lia_k)). change (2 ^ 1) with 2 in *. lia.
Qed.

(** +0xab8 -> ret on the fake path, then the post *)
Lemma post_fake : forall R4 m4 F FL R5 m5,
  PF m4 R4 F FL -> FL = AFake_iface.fflag L 2 F ->
  BPOST (M0:=m4) (S:=S) (pb:=pb) (F:=F) (s1:=s1) (spb:=s1) rr (getr R4 8) (getr R4 18) (getr R4 26) (getr R4 3) (getr R4 4)
    R5 m5 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R5 ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word) m5 s6a_rom) (mkst R' ra M' s6a_rom)
    /\ POST3 R' M'.
Proof using FpK FpU G1 G2 GL15 GRET GS0 GS16 GSb GSf Gbits Gbl Gfk Glb Glo Glt Glw Gnx Gpb GtyC GtyD Gu0 Gu16 Gwk HFH HFR.
  intros R4 m4 F FL R5 m5 [P_KC P8 P18 P26 P3 P4 P_B P_IM P_SA P_sv P_heap P_ag P_fk P_gr P_stk NUM P_Fw P_apart P_cfl P_wfl P_wF P_shw]
         EFL (B10 & (cnt & SV & IM5 & SVin5) & B8 & B18 & B26 & B27 & B2 & B3 & B4).
  pose proof NUM as N. unfold NUMf in N.
  destruct N as (HAT & U0 & U47 & U16 & Hs1b & Hs132 & S0 & S16 & SU & SI & SA_ & AI & AA & F0 & F64 & FP1 & FP2 & FL12 & _ & _ & _).
  assert (EIT : ITSTK_a = 4528) by reflexivity.
  assert (Gpb' : S + 136 <= pb <= S + 140) by (destruct Gpb; lia).
  destruct IM5 as (AG5 & GR5 & CW5 & LW5 & BW5 & CT5 & LT5 & BT5 & _ & _ & _ & CN5 & CB5 & _).
  pose proof (fun x Hx => rngW5 usp s1 S (ABase.al_fake L) F FL pb x NUM Gpb' Hx) as Q5.
  assert (SA5 : SA m5) by (eapply SA_step; [exact P_SA | exact AG5 | intros x Hx; exact (proj1 (Q5 x Hx))]).
  assert (ESF : shadow_of F = F / 2 ^ 3 + 2147450880) by apply shadow_of_div.
  assert (EN256 : Z.of_nat (nshz F 256) = 32) by (rewrite nshz8 by klia; reflexivity).
  (* the return path *)
  assert (Husp : ATOP + 4096 <= usp - 4528 /\ usp <= 2 ^ 47 /\ usp mod 16 = 0) by lia.
  assert (W8 : getr R5 8 = zw usp) by (rewrite B8; exact P8).
  assert (W18 : getr R5 18 = zw F) by (rewrite B18; exact P18).
  assert (W26 : getr R5 26 = zw (F / 2 ^ 3 + 2147450880)) by (rewrite B26; exact P26).
  assert (Fw : F + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= F) by (unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in P_Fw; lia).
  assert (SV5 : fcells s6a_segs (usp - 256) m5 (SAVEDi R)).
  { eapply (fcells_keep _ _ _ _ _ (usp - 104) usp); [exact P_sv | exact AG5 | | | lia | lia].
    - intros e He. pose proof (SAVEDi_rng R e He) as Hr. destruct e as [[o w] v]. cbv beta iota in *. split; lia.
    - intros x Hx. exact (proj1 (proj2 (Q5 x Hx))). }
  assert (CF5 : cell s6a_segs m5 (F + 248) 8 FL).
  { eapply cell_keep; [exact P_cfl | exact AG5 | | lia | lia]. intros x Hx. cbn.
    destruct (Q5 x Hx) as (_ & _ & _ & _ & P & _). lia. }
  pose proof (wr_at_mapped m4 F 256 P_wF ltac:(lia_k)) as MF4.
  assert (SH4 : Mem.wr_at s6a_segs m4 (F / 2 ^ 3 + 2147450880) 32) by (unfold shw in P_shw; rewrite ESF, EN256 in P_shw; exact P_shw).
  assert (FD : 0 <= F / 2 ^ 3 <= 2 ^ 44) by (change (2 ^ 3) with 8; klia).
  pose proof (wr_at_mapped m4 _ 32 SH4 ltac:(lia_k)) as MSh4.
  pose proof (wr_at_mapped m4 FL 1 P_wfl ltac:(lia_k)) as MFL4.
  destruct (blk_EPf (usp:=usp) (regs0:=R) (ra:=ra) Husp G1 GRET R5 m5 F FL W8 W18 W26 B27 F0 F64 ltac:(lia_k) Fw ltac:(lia_k)
              SV5 CF5 (fun x Hx => GR5 x (MF4 x ltac:(lia_k))) (fun x Hx => GR5 x (MSh4 x ltac:(lia_k)))
              (fun x Hx => GR5 x (MFL4 x ltac:(lia_k)))
              ltac:(change 4528 with ITSTK_a; exact FpU)
              (fk_in RNG L F 256 FpK ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(unfold AFake_iface.FAKESZ in *; lia))
              (fk_sh RNG L F 32 FpK ltac:(unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Gfk; lia)
                 ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(lia_k))
              (fk_in RNG L FL 1 FpK ltac:(unfold AFake_iface.FAKESZ in *; lia) ltac:(unfold AFake_iface.FAKESZ in *; lia)))
    as (R6 & m6 & Ms6 & E2 & Ekept & Efr & AG6 & GR6 & FLz).
  pose proof (fun x Hx => rngW6 usp s1 S (ABase.al_fake L) F FL pb x NUM Hx) as Q6.
  assert (SA6 : SA m6) by (eapply SA_step; [exact SA5 | exact AG6 | intros x Hx; exact (proj1 (Q6 x Hx))]).
  destruct SA6 as (RT6 & _ & T1 & T2 & T3 & T4 & ZS6 & CL6 & MI6).
  exists R6, m6. split; [exact Ms6|].
  assert (S6 : forall x, in_franges [(F, 8); (F / 2 ^ 3 + 2147450880, 32); (FL, 1)] x -> x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q6 x Hx))))).
  unfold POST3.
  split; [rewrite (Efr 10%bv) by reflexivity; exact B10|].
  split; [apply it_ret_cases|].
  split; [exact E2|].
  split.
  { apply (CalleeKits6_free.frame_of_keeps [2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv it_clob_a R R6);
      [| vm_compute; reflexivity].
    intros k Hk. cbn [In] in Hk.
    destruct Hk as [<-|[<-|[<-|Hk] ] ].
    - rewrite E2. symmetry. exact G2.
    - rewrite (Efr 3%bv) by reflexivity. rewrite B3. exact P3.
    - rewrite (Efr 4%bv) by reflexivity. rewrite B4. exact P4.
    - apply Ekept. unfold ep_kept. destruct GSf as [_|_]; right; exact Hk. }
  split; [exact CL6|].
  split; [eapply cells_keep; [exact CT5 | exact AG6 | | lia | lia | lia]; intros x Hx; specialize (S6 x Hx); lia|].
  split; [eapply cells_keep; [exact CW5 | exact AG6 | | lia | lia | lia]; intros x Hx; specialize (S6 x Hx); lia|].
  split; [eapply cell_keep; [exact CN5 | exact AG6 | | lia | lia]; intros x Hx; specialize (S6 x Hx); cbn; lia|].
  split; [eapply cell_keep; [exact CB5 | exact AG6 | | lia | lia]; intros x Hx; specialize (S6 x Hx); cbn; lia|].
  split; [exact LT5|]. split; [exact LW5|]. split; [exact BT5|]. split; [exact BW5|].
  split; [exact ret0_facts|].
  split; [intros x Hx; apply GR6, GR5, P_gr, Hx|].
  split.
  { fold areas3. fold FO3. eapply agree_out_trans; [eapply agree_out_trans; [exact P_ag|] |].
    - eapply agree_out_weaken; [exact AG5 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (Q5 x Hx))))].
    - eapply agree_out_weaken; [exact AG6 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q6 x Hx)))))]. }
  split.
  { fold areas3. eapply fk_out_trans; [eapply fk_out_trans; [exact P_fk|] |].
    - eapply fk_out_agree; [exact AG5|]. intros x _ Hx NW. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[] ] ] ] ] ] ] ];
        try (exfalso; apply NW; unfold areas3; cbn [in_franges]; lia).
      + eapply not_lbkeep_win; [exact Glb | exact P_Fw | lia | apply P_apart; lia].
      + eapply not_lbkeep_win; [exact Glb | exact P_Fw | lia | apply P_apart; lia].
      + apply not_lbkeep_hi; [exact Glb | lia].
    - eapply fk_out_agree; [exact AG6|]. intros x _ Hx _. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[] ] ] ].
      + eapply not_lbkeep_win; [exact Glb | exact P_Fw | lia | apply P_apart; lia].
      + eapply not_lbkeep_win_shadow; [exact Glb | exact P_Fw | klia | lia | intros a Ha; apply P_apart; left; exact Ha
                                      | rewrite ESF; change (256 / 8) with 32; lia].
      + eapply not_lbkeep_win; [exact Glb | exact Gfk | unfold AFake_iface.FAKESZ; lia | apply P_apart; right; lia]. }
  split.
  { (* the heap: the body's writes, then the frame's release *)
    destruct GSb as (b & Hb & Hb1 & Hb2).
    assert (H5 : AHEAPa L RNG st (FKB2 F :: LB) m5).
    { eapply heap_step; [exact P_heap | exact AG5 | exact GR5 |]. unfold ITW.
      rewrite Forall_forall. intros p Hp. cbn [In] in Hp.
      repeat (destruct Hp as [<-|Hp]; [cbn [fst snd];
                first [ eapply acr_block; [right; exact Hb | lia | lia]
                      | eapply acr_fake; [left; reflexivity | lia | lia]
                      | apply acr_app; lia ] |]).
      destruct Hp. }
    eapply HFR; [exact H5 | | exact GR6 | rewrite <- EFL; exact FLz].
    eapply agree_out_weaken; [exact AG6|]. intros x Hx. cbn [in_franges] in *.
    rewrite <- EFL, ESF. change (AFake_iface.fk_fsize 2) with 256. change (256 / 8) with 32. lia. }
  split; [exact RT6|]. split; [exact MI6|]. split; [exact ZS6|].
  split.
  { unfold stk_shz0 in *. eapply shz0_keep; [eapply shz0_keep; [exact P_stk | exact AG5 |] | exact AG6 |];
      rewrite EIT, shadow_of_div, nshz8 by klia; change (2 ^ 3) with 8; change (4528 / 8) with 566; intros x Hx.
    - destruct (Q5 x Hx) as (_ & _ & _ & P & _). clear - P U16. klia.
    - destruct (Q6 x Hx) as (_ & _ & _ & _ & P). clear - P U16. klia. }
  split.
  { unfold stk_shw, shw in *. eapply wr_at_grow; [exact Gwk | rewrite EIT, shadow_of_div; change (2 ^ 3) with 8; klia |].
    intros x Hx. apply GR6, GR5, P_gr, Hx. }
  split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. exact T4.
Qed.

(** the real-stack path at +0x15c (stack_malloc returned 0; the frame is s1 - 160) *)
Record PR (m4 : word -> option byte) (R4 : bvmap 5 word) : Prop := MkPR {
  pr_KC : KCb (s1 - 160) s1 pb S lo codes (s1 - 160) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) R4;
  pr_r8 : getr R4 8 = zw usp;
  pr_r18 : getr R4 18 = zw 0;
  pr_r26 : getr R4 26 = zw ((s1 - 160) / 2 ^ 3 + 2147450880);
  pr_r3 : getr R4 3 = getr R 3;
  pr_r4 : getr R4 4 = getr R 4;
  pr_B : itb m4 S lo codes pb (s1 - 160) s1 lens;
  pr_IM : ITMEM m4 S pb (s1 - 160) s1 32768 m4 (itm_count_k lens lo 0) work tbl (S + 1384 + 4 * nx) bits (SV0 S (s1 - 160));
  pr_SA : SA m4;
  pr_sv : fcells s6a_segs (usp - 256) m4 (SAVEDi R);
  pr_heap : AHEAPa L RNG st LB m4;
  pr_ag : agree_out FO3 M m4;
  pr_fk : fk_keep_out areas3 LB M m4;
  pr_gr : forall x, M x <> None -> m4 x <> None;
  pr_stkA : shz0 s6a_segs m4 (usp - 4528) (s1 - 160 - (usp - 4528));
  pr_stkC : shz0 s6a_segs m4 s1 (usp - s1);
  pr_num : NUMr usp s1 S (ABase.al_fake L)
}.

Lemma NUMr_of : NUMr usp s1 S (ABase.al_fake L).
Proof using GS0 GS16 GSb GSf GSu Gak Gfk Glb Gu0 Gu16.
  pose proof (it_s1_range usp Gu16 ltac:(pose proof (@ATOP_range rc); unfold ATOP_MIN, ITSTK_a, ITFR_a, Callee6a.AM_STK in *; lia))
    as [E1 E2].
  pose proof usp47. pose proof S_win as (W1 & W2 & W3). pose proof fake_win as (V1 & V2 & V3).
  pose proof (@ATOP_range rc) as HAT. unfold ATOP_MIN, ATOP_MAX in HAT.
  unfold NUMr. unfold AFake_iface.FAKESZ, ITSTK_a, ITFR_a, Callee6a.AM_STK in *.
  repeat split; try lia.
Qed.

Lemma pre_real : forall R1 m1 R2 m2,
  getr R1 8 = zw usp -> getr R1 9 = zw s1 -> getr R1 19 = zw pb -> getr R1 20 = zw SHB ->
  getr R1 21 = zw (S + 808) -> getr R1 22 = zw (S + 168 + 2 * lo) -> getr R1 23 = zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) ->
  getr R1 25 = zw codes -> getr R1 3 = getr R 3 -> getr R1 4 = getr R 4 ->
  agree_out [(usp - ITSTK_a, ITSTK_a)] M m1 -> (forall x, M x <> None -> m1 x <> None) ->
  fcells s6a_segs (usp - 256) m1 (SAVEDi R) -> cell s6a_segs m1 (s1 + 120) 8 (S + 160) ->
  getr R2 10 = zw 0 -> getr R2 2 = zw s1 -> (forall r, reg_in r sm_clob = false -> getr R2 r = getr R1 r) ->
  agree_out (fake_out L ++ stk_out s1 SM_STK) m1 m2 -> fk_keep LB m1 m2 -> (forall x, m1 x <> None -> m2 x <> None) ->
  stk_shz0 s6a_segs m2 s1 SM_STK -> Mem.mem_inv s6a_segs m2 -> SA M -> AHEAPa L RNG st LB m2 ->
  exists R4 m4, mstepsF s6a_segs RNG (mkst R2 (zw IT_SMRET) m2 s6a_rom)
                               (mkst R4 ((waddr! (AddrAU.f_inflate_table + 0x15c)) : word) m4 s6a_rom)
    /\ PR m4 R4.
Proof using FpI FpU FpUs GL15 GS0 GS16 GSb GSf GSu GaS Gak Gbl Gbt Gbw Gcl Gcn Gcp Gct Gcw Gfk Glb Glo Glt Glw GmS Gms Gpb Gu0 Gu16 Gwk Gzk HFH HMS.
  intros R1 m1 R2 m2 K8 K9 K19 K20 K21 K22 K24 K25 K3 K4 AG1 GR1 SV1 C88 J10 J2 Jfr AG2 FK2 GR2 SZ2 MI2 SA0 HP2.
  pose proof NUMr_of as NUM. pose proof NUM as N. unfold NUMr in N.
  destruct N as (HAT & U0 & U47 & U16 & Hs1b & Hs132 & S0 & S16 & SU & SI & SA_ & AI & AA & _ & _ & _).
  pose proof (it_s1_range usp Gu16 ltac:(unfold ITFR_a; lia)) as [Hs1r _].
  assert (EIT : ITSTK_a = 4528) by reflexivity.
  assert (Hs1' : ATOP + 4096 <= s1 - 4096 /\ s1 + 256 <= 2 ^ 47 /\ s1 mod 32 = 0) by lia.
  assert (H9' : getr R2 9 = zw s1) by (rewrite (Jfr 9%bv) by reflexivity; exact K9).
  assert (H20' : getr R2 20 = zw SHB) by (rewrite (Jfr 20%bv) by reflexivity; exact K20).
  assert (MS2 : forall x : word, usp - 4528 <= bv_unsigned x < usp -> m2 x <> None)
    by (intros x Hx; apply GR2, GR1, Gms; rewrite EIT; lia).
  (* the stack window's shadow is writable, so mapped *)
  assert (WK : Mem.wr_at s6a_segs M ((usp - 4528) / 2 ^ 3 + 2147450880) 566).
  { unfold stk_shw, shw in Gwk. rewrite EIT, shadow_of_div in Gwk. rewrite <- nshz_stk. rewrite EIT. exact Gwk. }
  pose proof (wr_at_mapped M _ 566 WK ltac:(change (2 ^ 3) with 8; nlia_k)) as MSK.
  assert (MSh2 : forall x : word, (s1 - 160) / 2 ^ 3 + 2147450880 <= bv_unsigned x < (s1 - 160) / 2 ^ 3 + 2147450880 + 20 ->
                   m2 x <> None).
  { intros x Hx. apply GR2, GR1, MSK. change (2 ^ 3) with 8 in *. clear - Hx Hs1b Hs132 U16. nlia_k. }
  destruct (blk_SUr (s1:=s1) Hs1' R2 m2 J2 H9' J10 H20' (fun x Hx => MS2 x ltac:(lia_k)) (fun x Hx => MS2 x ltac:(lia_k))
              MSh2 (fun x Hx => MS2 x ltac:(lia_k))
              (win_in RNG _ _ (s1 - 4096) 4352 FpU ltac:(rewrite EIT; lia) ltac:(rewrite EIT; lia))
              (win_sh RNG _ _ (s1 - 160) 20 FpUs ltac:(rewrite EIT; lia) ltac:(rewrite EIT; Z.div_mod_to_equations; lia)
                 ltac:(rewrite EIT; reflexivity) ltac:(rewrite EIT; lia) ltac:(rewrite EIT; lia) ltac:(lia_k)))
    as (R3 & m3 & Ms3 & A1 & A2 & A10 & A11 & A12 & A18 & A23 & A26 & A27 & Afr & AG3 & GR3 & C112 & Z32 & Z96).
  pose proof (fun x (Hx : in_franges [(usp - ITSTK_a, ITSTK_a)] x) =>
                rngR1 usp s1 S (ABase.al_fake L) pb x NUM ltac:(rewrite EIT in Hx; exact Hx)) as Q1.
  pose proof (fun x Hx => rngR2 usp s1 S (ABase.al_fake L) pb x NUM (W2_norm x Hs132 ltac:(lia_k) Hx)) as Q2.
  pose proof (fun x Hx => rngR3 usp s1 S (ABase.al_fake L) pb x NUM Hx) as Q3.
  assert (SA1 : SA m1) by (eapply SA_step; [exact SA0 | exact AG1 | intros x Hx; exact (proj1 (Q1 x Hx))]).
  assert (SA2 : SA m2) by (eapply SA_step; [exact SA1 | exact AG2 | intros x Hx; exact (proj1 (Q2 x Hx))]).
  assert (SA3 : SA m3) by (eapply SA_step; [exact SA2 | exact AG3 | intros x Hx; exact (proj1 (Q3 x Hx))]).
  (* memset's window [s1 - 4256, s1 - 160): 160 bytes from the call's entry, the rest from stack_malloc's window *)
  assert (SZ3 : stk_shz0 s6a_segs m3 (s1 - 160) Callee6a.AM_STK).
  { unfold stk_shz0, Callee6a.AM_STK.
    assert (P1 : shz0 s6a_segs m3 (s1 - 4256) 160).
    { assert (P0 : shz0 s6a_segs M (s1 - 4256) 160).
      { unfold stk_shz0 in Gzk. rewrite EIT in Gzk.
        apply (ShadowKitA.shz0_sub s6a_segs M (usp - 4528) 4528); [lia | lia | lia | lia | lia | exact Gzk]. }
      assert (EA : shadow_of (s1 - 4256) = (s1 - 4256) / 8 + 2147450880 /\ Z.of_nat (nshz (s1 - 4256) 160) = 20).
      { rewrite shadow_of_div. change (2 ^ 3) with 8. split; [reflexivity | rewrite nshz8 by (nlia_k); reflexivity]. }
      eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [exact P0 | exact AG1 |] | exact AG2 |] | exact AG3 |];
        rewrite (proj1 EA), (proj2 EA); intros x Hx.
      - destruct (Q1 x Hx) as (_ & _ & _ & P). clear - P Hs1b Hs132 U16. nlia_k.
      - destruct (Q2 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. nlia_k.
      - destruct (Q3 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. nlia_k. }
    assert (P2 : shz0 s6a_segs m3 (s1 - 4096) 3936).
    { assert (P0 : shz0 s6a_segs m2 (s1 - 4096) 3936).
      { unfold stk_shz0, SM_STK in SZ2. apply (ShadowKitA.shz0_sub s6a_segs m2 (s1 - 4096) 4096); [lia | lia | lia | lia | lia | exact SZ2]. }
      eapply shz0_keep; [exact P0 | exact AG3 |]. rewrite shadow_of_div, nshz8 by (nlia_k).
      change (2 ^ 3) with 8. change (3936 / 8) with 492. intros x Hx.
      destruct (Q3 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. nlia_k. }
    replace (s1 - 160 - 4096) with (s1 - 4256) by lia. replace 4096 with (160 + 3936) by lia.
    apply ShadowKitA.shz0_app; [lia | lia | lia | nlia_k | nlia_k | lia | exact P1 |].
    replace (s1 - 4256 + 160) with (s1 - 4096) by lia. exact P2. }
  (* __asan_memset(count, 0, 32) at sp = s1 - 160 *)
  set (RLO := 64 * ((s1 - 160 + 32) / 64)).
  assert (HRLO : s1 - 192 <= RLO <= s1 - 128 /\ RLO mod 64 = 0) by (subst RLO; nlia_k).
  assert (SHW3 : shw s6a_segs m3 RLO 128).
  { assert (W0 : shw s6a_segs M RLO 128).
    { unfold stk_shw in Gwk. rewrite EIT in Gwk. apply (ShadowKitA.shw_sub s6a_segs M (usp - 4528) 4528); [lia | lia | lia | lia | lia | exact Gwk]. }
    unfold shw in *. eapply wr_at_grow; [exact W0 | rewrite shadow_of_div; change (2 ^ 3) with 8; nlia_k |].
    intros x Hx. apply GR3, GR2, GR1, Hx. }
  assert (MSP : 0 < 32 -> shz s6a_segs m3 (s1 - 160 + 32) 32 /\ Callee6a.asan_win m3 (s1 - 160 + 32) 32).
  { intros _. split; [apply shz0_shz; [lia | lia | exact Z32]|]. unfold Callee6a.asan_win.
    split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|]. split; [lia|]. exists RLO, (RLO + 128).
    split; [lia|]. split; [nlia_k|]. split; [lia|]. split; [lia|].
    replace (RLO + 128 - RLO) with 128 by lia. exact SHW3. }
  assert (MM3 : mapped m3 (s1 - 160 + 32) 32) by (intros x Hx; apply GR3, MS2; lia).
  assert (MW3 : mapped m3 (s1 - 160 - Callee6a.AM_STK) Callee6a.AM_STK)
    by (intros x Hx; unfold Callee6a.AM_STK in Hx; apply GR3, MS2; lia).
  assert (HL3 : HIGHMEM_LO <= s1 - 160 - Callee6a.AM_STK) by (unfold HIGHMEM_LO, Callee6a.AM_STK; lia).
  assert (DS3 : s1 - 160 + 32 + 32 <= s1 - 160 - Callee6a.AM_STK \/ s1 - 160 <= s1 - 160 + 32) by (right; lia).
  assert (RO : ret_ok (zw IT_MSRET)) by (apply ret_ok_even; unfold IT_MSRET; rewrite u_zw_small by lia; reflexivity).
  assert (RT3 : rt_cellsA m3) by exact (proj1 SA3).
  assert (MI3 : Mem.mem_inv s6a_segs m3) by exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SA3)))))))).
  (* the twin's       HMS's compound premises one per goal, HMo cleared in each *)
  pose proof (HMS RNG m3 R3 (s1 - 160 + 32) 0 32 (zw IT_MSRET) (s1 - 160) ltac:(lia_k) ltac:(lia_k) ltac:(lia_k) ltac:(lia_k) MM3 MSP RT3 MI3 HL3 ltac:(lia_k) SZ3 MW3 DS3 RO A1 A2 A10 A11 A12 FpI) as HMo.
  match type of HMo with ?P -> _ => assert (HMp : P) end.
  { clear HMo. exact (win_in RNG _ _ (s1 - 160 - Callee6a.AM_STK) Callee6a.AM_STK FpU ltac:(rewrite EIT; unfold Callee6a.AM_STK; lia) ltac:(rewrite EIT; unfold Callee6a.AM_STK; lia)). }
  specialize (HMo HMp). clear HMp.
  match type of HMo with ?P -> _ => assert (HMp : P) end.
  { clear HMo. exact (win_in RNG _ _ (s1 - 160 + 32) 32 FpU ltac:(rewrite EIT; lia) ltac:(rewrite EIT; lia)). }
  specialize (HMo HMp). clear HMp.
  match type of HMo with ?P -> _ => assert (HMp : P) end.
  { clear HMo. intros _. refine (win_shad_of RNG _ _ (s1 - 160 + 32) 32 FpUs _ _ _ _ _).
    - rewrite EIT; lia.
    - rewrite EIT; Z.div_mod_to_equations; lia.
    - rewrite EIT; reflexivity.
    - rewrite EIT; Z.div_mod_to_equations; lia.
    - rewrite EIT; Z.div_mod_to_equations; lia. }
  specialize (HMo HMp). clear HMp.
  destruct HMo as (R4 & m4 & Ms4 & B10 & B2 & Bfr & Bfill & AG4 & Bstk & GR4 & Bmi).
  pose proof (fun x Hx => rngR4 usp s1 S (ABase.al_fake L) pb x NUM
                (W4g (s1 - 160) x ltac:(nlia_k) ltac:(lia_k) Hx)) as Q4.
  assert (SA4 : SA m4) by (eapply SA_step; [exact SA3 | exact AG4 | intros x Hx; exact (proj1 (Q4 x Hx))]).
  exists R4, m4. split.
  { eapply mstepsF_trans; [exact Ms3|]. rewrite <- Epc15. exact Ms4. }
  assert (KK : forall k : reg, reg_in k Callee6a.asan_mem_clob = false -> reg_in k su_clob = false ->
                 reg_in k sm_clob = false -> getr R4 k = getr R1 k).
  { intros k E1 E2 E3. rewrite (Bfr k E1), (Afr k E2), (Jfr k E3). reflexivity. }
  assert (QS : forall F' m m', agree_out F' m m' -> (forall x, in_franges F' x -> x < S \/ S + 7176 <= x) ->
             forall P sd w n f, cells s6a_segs m P sd w n f -> S <= P -> P + sd * n <= S + 7176 -> Z.of_nat w <= sd ->
             cells s6a_segs m' P sd w n f).
  { intros F' m m' AG HF P sd w n f H H1 H2 H3. eapply cells_keep; [exact H | exact AG | | exact H3 | lia | lia].
    intros x Hx. specialize (HF x Hx). lia. }
  assert (QC : forall F' m m', agree_out F' m m' -> (forall x, in_franges F' x -> x < S \/ S + 7176 <= x) ->
             forall a w v, cell s6a_segs m a w v -> S <= a -> a + Z.of_nat w <= S + 7176 -> cell s6a_segs m' a w v).
  { intros F' m m' AG HF a w v H H1 H2. eapply cell_keep; [exact H | exact AG | | lia | lia].
    intros x Hx. specialize (HF x Hx). lia. }
  assert (S1 : forall x, in_franges [(usp - ITSTK_a, ITSTK_a)] x -> x < S \/ S + 7176 <= x) by (intros x Hx; exact (proj1 (proj2 (Q1 x Hx)))).
  assert (S2 : forall x, in_franges (fake_out L ++ stk_out s1 SM_STK) x -> x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q2 x Hx))))).
  assert (S3 : forall x, in_franges [(s1 - 4096, 8); (s1 + 144, 8); (s1 - 160, 24); ((s1 - 160) / 2 ^ 3 + 2147450880, 20)] x ->
                 x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q3 x Hx))))).
  assert (S4 : forall x, in_franges ((s1 - 160 + 32, 32) :: stk_out (s1 - 160) Callee6a.AM_STK) x -> x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q4 x Hx))))).
  assert (CL4 : cells s6a_segs m4 (S + 168) 2 2 320 (arr_get lens)) by (s4 QS AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gcl).
  assert (CW4 : cells s6a_segs m4 (S + 808) 2 2 288 (arr_get work)) by (s4 QS AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gcw).
  assert (CT4 : cells s6a_segs m4 (S + 1384) 4 4 1444 (arr_get tbl)) by (s4 QS AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gct).
  assert (CN4 : cell s6a_segs m4 (S + 160) 8 (S + 1384 + 4 * nx)) by (c4 QC AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gcn).
  assert (CP4 : cell s6a_segs m4 pb 4 bits) by (c4 QC AG1 AG2 AG3 AG4 S1 S2 S3 S4 Gcp).
  assert (C88' : cell s6a_segs m4 (s1 + 120) 8 (S + 160)).
  { eapply cell_keep; [eapply cell_keep; [eapply cell_keep; [exact C88 | exact AG2 | | lia | lia] | exact AG3 | | lia | lia]
                      | exact AG4 | | lia | lia]; intros x Hx; cbn.
    - destruct (Q2 x Hx) as (_ & _ & _ & _ & _ & P). lia.
    - destruct (Q3 x Hx) as (_ & _ & _ & _ & _ & P). lia.
    - destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & P & _). lia. }
  assert (C112' : cell s6a_segs m4 (s1 + 144) 8 (s1 - 160)).
  { eapply cell_keep; [exact C112 | exact AG4 | | lia | lia]. intros x Hx. cbn.
    destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & _ & P & _). lia. }
  assert (CC4 : cells s6a_segs m4 (s1 - 160 + 32) 2 2 16 (arr_get (itm_count_k lens lo 0))).
  { intros i Hi. rewrite itm_count_k_0 by lia. rewrite it_zero_count_spec.
    apply (cells0_of_filled m4 (s1 - 160 + 32) 16); [replace (s1 - 160 + 32 + 2 * 16) with (s1 - 160 + 32 + 32) by lia; exact Bfill | lia | lia | lia | exact Hi]. }
  constructor.
  - unfold KCb. repeat split.
    + exact B2.
    + rewrite KK by reflexivity. exact K9.
    + rewrite KK by reflexivity. exact K19.
    + rewrite KK by reflexivity. exact K20.
    + rewrite KK by reflexivity. exact K21.
    + rewrite KK by reflexivity. exact K22.
    + rewrite KK by reflexivity. exact K24.
    + rewrite (Bfr 24%bv) by reflexivity. exact A23.
    + rewrite KK by reflexivity. exact K25.
    + rewrite (Bfr 27%bv) by reflexivity. exact A27.
  - rewrite KK by reflexivity. exact K8.
  - rewrite (Bfr 18%bv) by reflexivity. exact A18.
  - rewrite (Bfr 26%bv) by reflexivity. exact A26.
  - rewrite KK by reflexivity. exact K3.
  - rewrite KK by reflexivity. exact K4.
  - assert (ES : shadow_of (s1 - 160 + 32) = (s1 - 160) / 2 ^ 3 + 2147450884
                 /\ shadow_of (s1 - 160 + 96) = (s1 - 160) / 2 ^ 3 + 2147450892).
    { rewrite !shadow_of_div. change (2 ^ 3) with 8. clear - Hs132 Hs1b U0 HAT. split; nlia_k. }
    constructor.
    + clear - S0 S16 SU U47. lia.
    + clear - Hs1b Hs132 U0 U47 HAT. nlia_k.
    + clear - Hs1b Hs132 U47 U0 HAT. lia.
    + exact Gpb.
    + exact Glo.
    + right. lia.
    + lia.
    + left. lia.
    + exact GaS.
    + unfold amem_rng, SHB, HIGHMEM_LO. lia.
    + unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite EIT in Gak. lia.
    + exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SA4))))))).
    + eapply shz0_keep; [exact Z32 | exact AG4 |]. rewrite (proj1 ES), nshz8 by (nlia_k). intros x Hx.
      destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & _ & _ & P & _). change (32 / 8) with 4. change (2 ^ 3) with 8. lia.
    + eapply shz0_keep; [exact Z96 | exact AG4 |]. rewrite (proj2 ES), nshz8 by (nlia_k). intros x Hx.
      destruct (Q4 x Hx) as (_ & _ & _ & _ & _ & _ & _ & _ & P). change (32 / 8) with 4. change (2 ^ 3) with 8. lia.
    + intros x Hx. apply GR4, GR3, GR2, GR1, GmS, Hx.
    + intros x Hx. apply GR4, GR3, MS2. lia.
    + intros x Hx. apply GR4, GR3, MS2. lia.
    + exact CL4.
    + exact Gbl.
    + exact GL15.
  - unfold ITMEM. split; [apply agree_out_refl|]. split; [intros x Hx; exact Hx|].
    split; [exact CW4|]. split; [exact Glw|]. split; [exact Gbw|].
    split; [exact CT4|]. split; [exact Glt|]. split; [exact Gbt|].
    split; [exact CC4|]. split; [apply itm_count_k_len|].
    split; [intros i Hi; rewrite itm_count_k_0 by lia; rewrite it_zero_count_spec; lia|].
    split; [exact CN4|]. split; [exact CP4|].
    unfold SV0. apply fcells_cons; [exact C88'|]. apply fcells_cons; [exact C112'|]. apply fcells_nil.
  - exact SA4.
  - eapply (fcells_keep _ _ _ _ _ (usp - 104) usp);
      [eapply (fcells_keep _ _ _ _ _ (usp - 104) usp);
         [eapply (fcells_keep _ _ _ _ _ (usp - 104) usp); [exact SV1 | exact AG2 | | | lia | lia]
         | exact AG3 | | | lia | lia]
      | exact AG4 | | | lia | lia].
    all: try (intros e He; pose proof (SAVEDi_rng R e He) as Hr; destruct e as [[o w] v]; cbv beta iota in *; split; lia).
    + intros x Hx. exact (proj1 (proj2 (Q2 x Hx))).
    + intros x Hx. exact (proj1 (proj2 (Q3 x Hx))).
    + intros x Hx. exact (proj1 (proj2 (Q4 x Hx))).
  - eapply heap_step; [eapply heap_step; [exact HP2 | exact AG3 | exact GR3 |] | exact AG4 | exact GR4 |].
    + constructor; [|constructor; [|constructor; [|constructor; [|constructor] ] ] ]; cbn [fst snd].
      * apply acr_app; lia.
      * apply acr_app; lia.
      * apply acr_app; lia.
      * rewrite <- shadow_of_div. apply acr_app_shadow; [lia | nlia_k | lia].
    + unfold stk_out. constructor; [|constructor; [|constructor; [|constructor] ] ]; cbn [fst snd].
      * apply acr_app; lia.
      * apply acr_app; unfold Callee6a.AM_STK; lia.
      * rewrite (nshz8 (s1 - 160 - Callee6a.AM_STK) Callee6a.AM_STK) by (unfold Callee6a.AM_STK; nlia_k).
        apply acr_app_shadow; unfold Callee6a.AM_STK; [lia | nlia_k | change (4096 / 8) with 512; lia].
  - eapply agree_out_trans; [eapply agree_out_trans; [eapply agree_out_trans; [|] |] |].
    + eapply agree_out_weaken; [exact AG1 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (Q1 x Hx))))].
    + eapply agree_out_weaken; [exact AG2 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q2 x Hx)))))].
    + eapply agree_out_weaken; [exact AG3 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q3 x Hx)))))].
    + eapply agree_out_weaken; [exact AG4 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q4 x Hx)))))].
  - eapply fk_out_trans; [eapply fk_out_trans; [eapply fk_out_trans; [|] |] |].
    + eapply fk_out_agree; [exact AG1|]. intros x _ Hx _. cbn [in_franges] in Hx. apply not_lbkeep_hi; [exact Glb | lia].
    + apply fk_out_keep. exact FK2.
    + eapply fk_out_agree; [exact AG3|]. intros x _ Hx _. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[] ] ] ] ].
      * apply not_lbkeep_hi; [exact Glb | lia].
      * apply not_lbkeep_hi; [exact Glb | lia].
      * apply not_lbkeep_hi; [exact Glb | lia].
      * apply (not_lbkeep_stkshadow x (s1 - 160)); [exact Glb | lia | nlia_k | change (2 ^ 3) with 8 in Hx; nlia_k].
    + eapply fk_out_agree; [exact AG4|]. intros x _ Hx _.
      apply W4g in Hx; [| nlia_k | lia]. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[] ] ] ].
      * apply not_lbkeep_hi; [exact Glb | lia].
      * apply not_lbkeep_hi; [exact Glb | lia].
      * apply (not_lbkeep_stkshadow x (s1 - 160 - 4096)); [exact Glb | lia | nlia_k | nlia_k].
  - intros x Hx. apply GR4, GR3, GR2, GR1, Hx.
  - (* [usp - 4528, s1 - 160): the call's entry below memset's window (16 bytes when s1 = usp - 256), then the window *)
    assert (PB : shz0 s6a_segs m4 (s1 - 4256) 4096)
      by (unfold stk_shz0, Callee6a.AM_STK in Bstk; replace (s1 - 4256) with (s1 - 160 - 4096) by lia; exact Bstk).
    destruct Hs1r as [Es|Es].
    + assert (PA : shz0 s6a_segs m4 (usp - 4528) 16).
      { assert (P0 : shz0 s6a_segs M (usp - 4528) 16).
        { unfold stk_shz0 in Gzk. rewrite EIT in Gzk.
          apply (ShadowKitA.shz0_sub s6a_segs M (usp - 4528) 4528); [lia | lia | lia | lia | lia | exact Gzk]. }
        assert (EA : shadow_of (usp - 4528) = (usp - 4528) / 8 + 2147450880 /\ Z.of_nat (nshz (usp - 4528) 16) = 2).
        { rewrite shadow_of_div. change (2 ^ 3) with 8. split; [reflexivity | rewrite nshz8 by (nlia_k); reflexivity]. }
        eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [exact P0 | exact AG1 |] | exact AG2 |] | exact AG3 |] | exact AG4 |];
          rewrite (proj1 EA), (proj2 EA); intros x Hx.
        - destruct (Q1 x Hx) as (_ & _ & _ & P). clear - P U16. nlia_k.
        - destruct (Q2 x Hx) as (_ & _ & _ & _ & P & _). clear - P Es Hs132 U16. nlia_k.
        - destruct (Q3 x Hx) as (_ & _ & _ & _ & P & _). clear - P Es Hs132 U16. nlia_k.
        - destruct (Q4 x Hx) as (_ & _ & _ & _ & P & _). clear - P Es Hs132 U16. nlia_k. }
      rewrite Es in PB |- *.
      replace (usp - 256 - 160 - (usp - 4528)) with (16 + 4096) by lia.
      apply ShadowKitA.shz0_app; [lia | lia | lia | nlia_k | nlia_k | lia | exact PA |].
      replace (usp - 4528 + 16) with (usp - 256 - 4256) by lia. exact PB.
    + rewrite Es in PB |- *.
      replace (usp - 272 - 160 - (usp - 4528)) with 4096 by lia. replace (usp - 4528) with (usp - 272 - 4256) by lia. exact PB.
  - assert (PC0 : shz0 s6a_segs M s1 (usp - s1)).
    { unfold stk_shz0 in Gzk. rewrite EIT in Gzk.
      apply (ShadowKitA.shz0_sub s6a_segs M (usp - 4528) 4528); [lia | lia | lia | lia | lia | exact Gzk]. }
    assert (EC : shadow_of s1 = s1 / 8 + 2147450880 /\ Z.of_nat (nshz s1 (usp - s1)) = (usp - s1) / 8).
    { rewrite shadow_of_div. change (2 ^ 3) with 8. split; [reflexivity | apply nshz8; nlia_k]. }
    eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [eapply shz0_keep; [exact PC0 | exact AG1 |] | exact AG2 |] | exact AG3 |] | exact AG4 |];
      rewrite (proj1 EC), (proj2 EC); intros x Hx.
    + destruct (Q1 x Hx) as (_ & _ & _ & P). clear - P Hs1b Hs132 U16. nlia_k.
    + destruct (Q2 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. nlia_k.
    + destruct (Q3 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. nlia_k.
    + destruct (Q4 x Hx) as (_ & _ & _ & _ & P & _). clear - P Hs1b Hs132 U16. nlia_k.
  - exact NUM.
Qed.

(** +0xab8 -> ret on the real-stack path, then the post *)
Lemma post_real : forall R4 m4 R5 m5,
  PR m4 R4 ->
  BPOST (M0:=m4) (S:=S) (pb:=pb) (F:=s1 - 160) (s1:=s1) (spb:=s1 - 160) rr (getr R4 8) (getr R4 18) (getr R4 26)
    (getr R4 3) (getr R4 4) R5 m5 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R5 ((waddr! (AddrAU.f_inflate_table + 0xcc0)) : word) m5 s6a_rom) (mkst R' ra M' s6a_rom)
    /\ POST3 R' M'.
Proof using FpU FpUs G1 G2 GL15 GRET GS0 GS16 GSb GSf Gbits Gbl Glb Glo Glt Glw Gms Gnx Gpb GtyC GtyD Gu0 Gu16 Gwk HFH.
  intros R4 m4 R5 m5 [P_KC P8 P18 P26 P3 P4 P_B P_IM P_SA P_sv P_heap P_ag P_fk P_gr P_A P_C NUM]
         (B10 & (cnt & SV & IM5 & SVin5) & B8 & B18 & B26 & B27 & B2 & B3 & B4).
  pose proof NUM as N. unfold NUMr in N.
  destruct N as (HAT & U0 & U47 & U16 & Hs1b & Hs132 & S0 & S16 & SU & SI & SA_ & AI & AA & _ & _ & _).
  assert (EIT : ITSTK_a = 4528) by reflexivity.
  assert (Gpb' : S + 136 <= pb <= S + 140) by (destruct Gpb; lia).
  destruct IM5 as (AG5 & GR5 & CW5 & LW5 & BW5 & CT5 & LT5 & BT5 & _ & _ & _ & CN5 & CB5 & _).
  pose proof (fun x Hx => rngR5 usp s1 S (ABase.al_fake L) pb x NUM Gpb' Hx) as Q5.
  assert (SA5 : SA m5) by (eapply SA_step; [exact P_SA | exact AG5 | intros x Hx; exact (proj1 (Q5 x Hx))]).
  assert (Husp : ATOP + 4096 <= usp - 4528 /\ usp <= 2 ^ 47 /\ usp mod 16 = 0) by lia.
  assert (W8 : getr R5 8 = zw usp) by (rewrite B8; exact P8).
  assert (W18 : getr R5 18 = zw 0) by (rewrite B18; exact P18).
  assert (W26 : getr R5 26 = zw ((s1 - 160) / 2 ^ 3 + 2147450880)) by (rewrite B26; exact P26).
  assert (SV5 : fcells s6a_segs (usp - 256) m5 (SAVEDi R)).
  { eapply (fcells_keep _ _ _ _ _ (usp - 104) usp); [exact P_sv | exact AG5 | | | lia | lia].
    - intros e He. pose proof (SAVEDi_rng R e He) as Hr. destruct e as [[o w] v]. cbv beta iota in *. split; lia.
    - intros x Hx. exact (proj1 (proj2 (Q5 x Hx))). }
  assert (MS5 : forall x : word, usp - 4528 <= bv_unsigned x < usp -> m5 x <> None)
    by (intros x Hx; apply GR5, P_gr, Gms; rewrite EIT; lia).
  assert (WK : Mem.wr_at s6a_segs M ((usp - 4528) / 2 ^ 3 + 2147450880) 566).
  { unfold stk_shw, shw in Gwk. rewrite EIT, shadow_of_div in Gwk. rewrite <- nshz_stk. rewrite EIT. exact Gwk. }
  pose proof (wr_at_mapped M _ 566 WK ltac:(change (2 ^ 3) with 8; nlia_k)) as MSK.
  assert (MSh5 : forall x : word, (s1 - 160) / 2 ^ 3 + 2147450880 <= bv_unsigned x < (s1 - 160) / 2 ^ 3 + 2147450880 + 20 ->
                   m5 x <> None).
  { intros x Hx. apply GR5, P_gr, MSK. change (2 ^ 3) with 8 in *. clear - Hx Hs1b Hs132 U16. nlia_k. }
  destruct (blk_EPr (usp:=usp) (regs0:=R) (ra:=ra) Husp G1 GRET R5 m5 (s1 - 160) W8 W18 W26 B27 ltac:(lia_k) ltac:(lia_k)
              ltac:(nlia_k) SV5 (fun x Hx => MS5 x ltac:(lia_k)) MSh5
              ltac:(change 4528 with ITSTK_a; exact FpU)
              (win_in RNG _ _ (s1 - 160) 160 FpU ltac:(rewrite EIT; lia) ltac:(rewrite EIT; lia))
              (win_sh RNG _ _ (s1 - 160) 20 FpUs ltac:(rewrite EIT; lia) ltac:(rewrite EIT; Z.div_mod_to_equations; lia)
                 ltac:(rewrite EIT; reflexivity) ltac:(rewrite EIT; lia) ltac:(rewrite EIT; lia) ltac:(lia_k)))
    as (R6 & m6 & Ms6 & E2 & Ekept & Efr & AG6 & GR6 & Z20).
  pose proof (fun x Hx => rngR6 usp s1 S (ABase.al_fake L) pb x NUM Hx) as Q6.
  assert (SA6 : SA m6) by (eapply SA_step; [exact SA5 | exact AG6 | intros x Hx; exact (proj1 (Q6 x Hx))]).
  destruct SA6 as (RT6 & _ & T1 & T2 & T3 & T4 & ZS6 & CL6 & MI6).
  exists R6, m6. split; [exact Ms6|].
  assert (S6 : forall x, in_franges [(s1 - 160, 8); ((s1 - 160) / 2 ^ 3 + 2147450880, 20)] x -> x < S \/ S + 7176 <= x)
    by (intros x Hx; exact (proj1 (proj2 (proj2 (Q6 x Hx))))).
  unfold POST3.
  split; [rewrite (Efr 10%bv) by reflexivity; exact B10|].
  split; [apply it_ret_cases|].
  split; [exact E2|].
  split.
  { apply (CalleeKits6_free.frame_of_keeps [2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv it_clob_a R R6);
      [| vm_compute; reflexivity].
    intros k Hk. cbn [In] in Hk.
    destruct Hk as [<-|[<-|[<-|Hk] ] ].
    - rewrite E2. symmetry. exact G2.
    - rewrite (Efr 3%bv) by reflexivity. rewrite B3. exact P3.
    - rewrite (Efr 4%bv) by reflexivity. rewrite B4. exact P4.
    - apply Ekept. unfold ep_kept. destruct GSf as [_|_]; right; exact Hk. }
  split; [exact CL6|].
  split; [eapply cells_keep; [exact CT5 | exact AG6 | | lia | lia | lia]; intros x Hx; specialize (S6 x Hx); lia|].
  split; [eapply cells_keep; [exact CW5 | exact AG6 | | lia | lia | lia]; intros x Hx; specialize (S6 x Hx); lia|].
  split; [eapply cell_keep; [exact CN5 | exact AG6 | | lia | lia]; intros x Hx; specialize (S6 x Hx); cbn; lia|].
  split; [eapply cell_keep; [exact CB5 | exact AG6 | | lia | lia]; intros x Hx; specialize (S6 x Hx); cbn; lia|].
  split; [exact LT5|]. split; [exact LW5|]. split; [exact BT5|]. split; [exact BW5|].
  split; [exact ret0_facts|].
  split; [intros x Hx; apply GR6, GR5, P_gr, Hx|].
  split.
  { fold areas3. fold FO3. eapply agree_out_trans; [eapply agree_out_trans; [exact P_ag|] |].
    - eapply agree_out_weaken; [exact AG5 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (Q5 x Hx))))].
    - eapply agree_out_weaken; [exact AG6 | intros x Hx; apply FO3_of; exact (proj1 (proj2 (proj2 (proj2 (Q6 x Hx)))))]. }
  split.
  { fold areas3. eapply fk_out_trans; [eapply fk_out_trans; [exact P_fk|] |].
    - eapply fk_out_agree; [exact AG5|]. intros x _ Hx NW. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[] ] ] ] ] ] ] ];
        try (exfalso; apply NW; unfold areas3; cbn [in_franges]; lia).
      all: apply not_lbkeep_hi; [exact Glb | lia].
    - eapply fk_out_agree; [exact AG6|]. intros x _ Hx _. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[] ] ].
      + apply not_lbkeep_hi; [exact Glb | lia].
      + apply (not_lbkeep_stkshadow x (s1 - 160)); [exact Glb | lia | nlia_k
                                                   | change (2 ^ 3) with 8 in Hx; nlia_k]. }
  split.
  { destruct GSb as (b & Hb & Hb1 & Hb2).
    eapply heap_step; [eapply heap_step; [exact P_heap | exact AG5 | exact GR5 |] | exact AG6 | exact GR6 |].
    - unfold ITW. rewrite Forall_forall. intros p Hp. cbn [In] in Hp.
      repeat (destruct Hp as [<-|Hp]; [cbn [fst snd];
                first [ eapply acr_block; [exact Hb | lia | lia]
                      | apply acr_app; lia ] |]).
      destruct Hp.
    - constructor; [|constructor; [|constructor] ]; cbn [fst snd].
      + apply acr_app; lia.
      + rewrite <- shadow_of_div. apply acr_app_shadow; [lia | nlia_k | lia]. }
  split; [exact RT6|]. split; [exact MI6|]. split; [exact ZS6|].
  split.
  { (* [usp - 4528, s1 - 160) and [s1, usp) kept, [s1 - 160, s1) zeroed by the return path *)
    assert (PA : shz0 s6a_segs m6 (usp - 4528) (s1 - 160 - (usp - 4528))).
    { eapply shz0_keep; [eapply shz0_keep; [exact P_A | exact AG5 |] | exact AG6 |];
        rewrite shadow_of_div, nshz8 by (nlia_k); change (2 ^ 3) with 8; intros x Hx.
      - destruct (Q5 x Hx) as (_ & _ & _ & P). clear - P Hs1b Hs132 U16. nlia_k.
      - destruct (Q6 x Hx) as (_ & _ & _ & _ & P). clear - P Hs1b Hs132 U16. nlia_k. }
    assert (PC : shz0 s6a_segs m6 s1 (usp - s1)).
    { eapply shz0_keep; [eapply shz0_keep; [exact P_C | exact AG5 |] | exact AG6 |];
        rewrite shadow_of_div, nshz8 by (nlia_k); change (2 ^ 3) with 8; intros x Hx.
      - destruct (Q5 x Hx) as (_ & _ & _ & P). clear - P Hs1b Hs132 U16. nlia_k.
      - destruct (Q6 x Hx) as (_ & _ & _ & _ & P). clear - P Hs1b Hs132 U16. nlia_k. }
    assert (PF' : shz0 s6a_segs m6 (s1 - 160) 160).
    { replace 160 with (8 * 20) at 2 by lia. apply shz0_of_cells; [lia | nlia_k | lia | lia | exact Z20]. }
    unfold stk_shz0. rewrite EIT.
    assert (E1 : shz0 s6a_segs m6 (usp - 4528) (s1 - 160 - (usp - 4528) + 160)).
    { apply ShadowKitA.shz0_app; [lia | lia | lia | nlia_k | nlia_k | lia | exact PA |].
      replace (usp - 4528 + (s1 - 160 - (usp - 4528))) with (s1 - 160) by lia. exact PF'. }
    replace 4528 with (s1 - 160 - (usp - 4528) + 160 + (usp - s1)) at 2 by lia.
    apply ShadowKitA.shz0_app; [lia | lia | lia | nlia_k | nlia_k | lia | exact E1 |].
    replace (usp - 4528 + (s1 - 160 - (usp - 4528) + 160)) with s1 by lia. exact PC. }
  split.
  { unfold stk_shw, shw in *. eapply wr_at_grow; [exact Gwk | rewrite EIT, shadow_of_div; change (2 ^ 3) with 8; nlia_k |].
    intros x Hx. apply GR6, GR5, P_gr, Hx. }
  split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. exact T4.
Qed.

(** the whole call: the entry, __asan_stack_malloc_2, one of the two paths, the body, the return *)
Hypothesis G10 : getr R 10 = zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty).
Hypothesis G11 : getr R 11 = zw (S + 168 + 2 * lo).
Hypothesis G12 : getr R 12 = zw codes.
Hypothesis G13 : getr R 13 = zw (S + 160).
Hypothesis G14 : getr R 14 = zw pb.
Hypothesis G15 : getr R 15 = zw (S + 808).
Hypothesis GS1 : S + 7176 < 2 ^ 63.
Hypothesis Grod : rod6a_clear M.
Hypothesis Gtp : getr R 4 = zw RATP_A.
Hypothesis Gu1 : usp <= ABase.al_top L.
Hypothesis Gheap : AHEAPa L RNG st LB M.
Hypothesis Grt : rt_cellsA M.
Hypothesis Gmi : Mem.mem_inv s6a_segs M.
Hypothesis GzS : shz0 s6a_segs M S 7176.
Hypothesis Gtlb : shz s6a_segs M AddrAU.d_inflate_table__lbase 62.
Hypothesis Gtle : shz s6a_segs M AddrAU.d_inflate_table__lext 62.
Hypothesis Gtdb : shz0 s6a_segs M AddrAU.d_inflate_table__dbase 64.
Hypothesis Gtde : shz0 s6a_segs M AddrAU.d_inflate_table__dext 64.
Hypothesis HSM : BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 2.

Lemma Epc0 : zw A6a_ITABLE = ((waddr! AddrAU.f_inflate_table) : word).
Proof using. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma it_safe3 : it_safe ty lens lo codes tbl nx bits work = true.
Proof using GL15 Gbits Gbl Gll Glo Glt Glw Gnx GtyC GtyD.
  destruct Glo as (L0 & L1 & L2).
  apply ItCovMain.it_safe_true.
  all: first [ exact L2 | exact GtyC | exact GtyD | exact Gbits | exact (proj1 Gnx)
             | rewrite Glt; exact (proj2 Gnx) | rewrite Glw; lia | rewrite Glw; lia | exact L0 | rewrite Gll; lia
             | intros s Hs; split; [pose proof (Gbl (lo + s) ltac:(lia_k)); lia | apply GL15; lia] ].
Qed.

(* zlib 1.4 (                 ): the lens bound in the two-sided form ItPicA takes (through It6a_22.body_run) *)
Lemma GL15b : forall s, 0 <= s < codes -> 0 <= arr_get lens (lo + s) <= 15.
Proof using GL15 Gbl Glo.
  destruct Glo as (L0 & L1 & L2). intros s Hs.
  split; [pose proof (Gbl (lo + s) ltac:(lia_k)); lia | apply GL15; lia].
Qed.

Lemma ITW_rod : forall F' x, AddrAU.img_hi <= F' -> ROD6a_LO <= x < ROD6a_HI -> ~ in_franges (ITW S pb F' s1) x.
Proof using GS0 GS16 GSb GSf GSu Gak Gfk Glb Gpb Gu0 Gu16.
  intros F' x HF Hx Hin. pose proof S_win as (W1 & _ & _). pose proof NUMr_of as N. unfold NUMr in N.
  unfold ROD6a_LO, ROD6a_HI in Hx. unfold ITW in Hin. cbn [in_franges] in Hin. destruct Gpb; lia.
Qed.

Lemma main3 : exists R' M', mstepsF s6a_segs RNG (mkst R (zw A6a_ITABLE) M s6a_rom) (mkst R' ra M' s6a_rom) /\ POST3 R' M'.
Proof using FpI FpK FpS FpSs FpT FpU FpUs G1 G10 G11 G12 G13 G14 G15 G2 GL15 GRET GS0 GS1 GS16 GSb GSf GSu GaS Gak Gbits Gbl Gbt Gbw Gcl Gcn Gcp Gct Gcw Gfk Gheap Glb Gll Glo Glt Glw GmS Gmi Gms Gnx Gpb Grod Grt Gtdb Gtde Gtlb Gtle Gtp GtyC GtyD Gu0 Gu1 Gu16 Gwk GzS Gzk HFH HFR HMS HSM.
  assert (SA0 : SA M) by exact (conj Grt (conj Grod (conj Gtlb (conj Gtle (conj Gtdb (conj Gtde (conj GzS (conj Gcl Gmi)))))))).
  destruct (it_seg0a (M:=M) (R:=R) (ty:=ty) (S:=S) (lo:=lo) (codes:=codes) (pb:=pb) (usp:=usp)
              G10 G11 G12 G13 G14 G15 G2 Gpb (conj GS0 GS1) Glo Gu0 Gu16 Gms Gak Grt FpI FpU)
    as (R1 & m1 & Ms1 & K1 & K2 & K8 & K10 & K20 & K19 & K21 & K22 & K24 & K25 & K4 & K9 & K3 & AG1 & GR1 & SV1 & C88).
  pose proof NUMr_of as N. unfold NUMr in N.
  destruct N as (HAT & U0 & U47 & U16 & Hs1b & Hs132 & S0 & S16 & SU & SI & SA_ & AI & AA & _ & _ & _).
  assert (EIT : ITSTK_a = 4528) by reflexivity.
  assert (Q1 : forall x, in_franges [(usp - ITSTK_a, ITSTK_a)] x -> QA x)
    by (intros x Hx; rewrite EIT in Hx; exact (proj1 (rngR1 usp s1 S (ABase.al_fake L) pb x NUMr_of Hx))).
  assert (SA1 : SA m1) by (eapply SA_step; [exact SA0 | exact AG1 | exact Q1]).
  destruct SA1 as (RT1 & _ & _ & _ & _ & _ & _ & _ & MI1).
  assert (HP1 : AHEAPa L RNG st LB m1).
  { eapply heap_step; [exact Gheap | exact AG1 | exact GR1 |]. constructor; [|constructor]. cbn [fst snd].
    apply acr_app; rewrite EIT; lia. }
  assert (SZ1 : stk_shz0 s6a_segs m1 s1 SM_STK).
  { unfold stk_shz0, SM_STK.
    assert (P0 : shz0 s6a_segs M (s1 - 4096) 4096).
    { unfold stk_shz0 in Gzk. rewrite EIT in Gzk.
      apply (ShadowKitA.shz0_sub s6a_segs M (usp - 4528) 4528); [lia | lia | lia | lia | lia | exact Gzk]. }
    eapply shz0_keep; [exact P0 | exact AG1 |]. rewrite shadow_of_div, nshz8 by (nlia_k).
    change (2 ^ 3) with 8. intros x Hx. rewrite EIT in Hx. cbn [in_franges] in Hx.
    clear - Hx Hs1b Hs132 U16 U0 HAT. nlia_k. }
  assert (RO : ret_ok (zw IT_SMRET)) by (apply ret_ok_even; unfold IT_SMRET; rewrite u_zw_small by lia; reflexivity).
  destruct RT1 as (SB1 & UA1 & _).
  destruct (HSM L RNG st LB m1 R1 s1 160 (zw IT_SMRET) ltac:(right; right; left; reflexivity) HP1 UA1 SB1 MI1
              ltac:(unfold SM_STK; lia) ltac:(lia_k) SZ1
              ltac:(intros x Hx; unfold SM_STK in Hx; apply GR1, Gms; rewrite EIT; lia)
              ltac:(change (AFake_iface.fk_fsize 2) with 256; lia) RO K1 K2 (eq_trans K4 Gtp) K10
              FpI FpK (win_in RNG _ _ (s1 - SM_STK) SM_STK FpU ltac:(rewrite EIT; unfold SM_STK; lia)
                         ltac:(rewrite EIT; unfold SM_STK; lia)))
    as (R2 & m2 & F & Ms2 & J10 & J2 & Jfr & AG2 & FK2 & GR2 & SZ2 & MI2 & [[F0 HP2] | (FP0 & F64 & FW & HP2 & SZF & SHW &
          (j0 & j1 & j2 & junk & RWC) & PL1 & PL2 & PL3 & PAP & WFL)]).
  - (* the real stack *)
    subst F.
    destruct (pre_real R1 m1 R2 m2 K8 K9 K19 K20 K21 K22 K24 K25 K3 K4 AG1 GR1 SV1 C88 J10 J2 Jfr AG2 FK2 GR2 SZ2 MI2 SA0 HP2)
      as (R4 & m4 & Ms4 & PRr).
    pose proof PRr as [P_KC _ _ _ _ _ P_B P_IM P_SA _ _ _ _ _ _ _ _].
    destruct P_SA as (_ & Rod4 & T1 & T2 & T3 & T4 & _).
    assert (FPIr : itfp RNG S (s1 - 160) s1).
    { constructor; [exact FpS | exact FpSs | | | | exact FpI | exact FpT].
      - apply (win_in RNG _ _ _ _ FpU); rewrite EIT; lia.
      - apply (win_sh RNG _ _ _ _ FpUs); rewrite ?EIT; first [reflexivity | Z.div_mod_to_equations; lia].
      - apply (win_in RNG _ _ _ _ FpU); rewrite EIT; lia. }
    destruct (@body_run fx m4 S lo codes pb (s1 - 160) s1 (s1 - 160) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) lens P_B ty nx bits tbl work
                Rod4 (fun x Hx => ITW_rod (s1 - 160) x ltac:(lia_k) Hx) T1 T2 T3 T4 eq_refl Gnx Glw Glt Gll Gbits it_safe3 (proj2 (proj2 Glo)) GL15b GtyC
                RNG FPIr R4 m4 P_KC P_IM)
      as (R5 & m5 & Ms5 & BP).
    destruct (post_real R4 m4 R5 m5 PRr BP) as (R' & M' & Ms6 & HP).
    exists R', M'. split; [|exact HP].
    rewrite Epc0. eapply mstepsF_trans; [exact Ms1|]. eapply mstepsF_trans; [exact Ms2|].
    eapply mstepsF_trans; [exact Ms4|]. eapply mstepsF_trans; [exact Ms5 | exact Ms6].
  - (* the fake frame *)
    change (AFake_iface.fk_fsize 2) with 256 in *.
    set (FL := AFake_iface.fflag L 2 F) in *.
    assert (NUMF : NUMf usp s1 S (ABase.al_fake L) F FL).
    { pose proof NUMr_of as N. unfold NUMr, NUMf in *. unfold AFake_iface.FAKESZ in *. lia. }
    destruct (pre_fake R1 m1 R2 m2 F FL K8 K9 K19 K20 K21 K22 K24 K25 K3 K4 AG1 GR1 SV1 C88 J10 J2 Jfr AG2 FK2 GR2 SZ2 MI2 SA0
                NUMF FW HP2 SHW (proj2 RWC) (flag_cell m2 F j0 j1 j2 junk FL RWC) PAP WFL)
      as (R4 & m4 & Ms4 & PFf).
    pose proof PFf as [P_KC _ _ _ _ _ P_B P_IM P_SA _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct P_SA as (_ & Rod4 & T1 & T2 & T3 & T4 & _).
    assert (FPIf : itfp RNG S F s1).
    { pose proof NUMF as N. unfold NUMf in N. unfold AFake_iface.FAKESZ in *.
      constructor; [exact FpS | exact FpSs | | | | exact FpI | exact FpT].
      - apply (fk_in RNG L); [exact FpK | lia | unfold AFake_iface.FAKESZ; lia].
      - apply (fk_sh RNG L); [exact FpK | unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in Gfk; lia | lia
                              | unfold AFake_iface.FAKESZ; lia | lia].
      - apply (win_in RNG _ _ _ _ FpU); rewrite EIT; lia. }
    destruct (@body_run fx m4 S lo codes pb F s1 s1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) lens P_B ty nx bits tbl work
                Rod4 (fun x Hx => ITW_rod F x ltac:(unfold AFake_iface.FAKESZ in *; lia) Hx) T1 T2 T3 T4 eq_refl Gnx Glw Glt Gll
                Gbits it_safe3 (proj2 (proj2 Glo)) GL15b GtyC RNG FPIf R4 m4 P_KC P_IM)
      as (R5 & m5 & Ms5 & BP).
    destruct (post_fake R4 m4 F FL R5 m5 PFf eq_refl BP) as (R' & M' & Ms6 & HP).
    exists R', M'. split; [|exact HP].
    rewrite Epc0. eapply mstepsF_trans; [exact Ms1|]. eapply mstepsF_trans; [exact Ms2|].
    eapply mstepsF_trans; [exact Ms4|]. eapply mstepsF_trans; [exact Ms5 | exact Ms6].
Qed.

End Main.
End FXG.
