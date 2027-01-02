(*                         (helper on                     , owner              ; whole text handed over       ): names
   only: CkAImg.<name> -> AsanW.AImg.<name> for 8 x asegs (the AU CkAImg Require-Exports AsanW/AImg, whose names do not resolve under the CkAImg
   qualifier;          's find). NO STATEMENT CHANGED in meaning.              's Both-route port follows. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   PATHS (             ,                      ): the Both package's AU21e.LibA.Shadow / AU21e.Spec.AsanEmbed are      's LibA.Shadow / Spec.AsanEmbed (definitions identical); AU21e.LibA.StepF stays (placed there); paths only.
   EDITS (             ,                     ): the tramp_alloc statics are AddrAU.d_tramp_* (as            's             row); absolute 11-15 addresses in comments dropped (each comment names its function). *)
(*                    (ASan (A), sub 21's checksum family): the facts between the frozen ASan statement layer
   (DUA/ShadowA, DUA/StackA r2, D6A/Segs6a) with D6U's memory words (E1/MemRel: mapped, agree_out; PropExec.rdn), and
   the kit's (AU21e/CkA: Lib.Mem.bytes_at, Lib.Frame.stk / munch, LibA.Shadow.unpoisoned / shadow_bytes, the runtime
   cells), in both directions. Every address they speak of lies outside the image, so a read there is an overlay read:
   the shadow (from SHB = 0x7fff8000, above img_hi) and the stack (in HighMem, LayoutA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec Hoare RefMemcpyLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZChecksum AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel CkMathAdler.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkATables. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAShadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require CkBridgeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import CkBridgeA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.

(** ** Memory, from the layer to the kit *)

(* D6U's buffer fact (an rdn read) is the kit's Lib.Mem.bytes_at *)
Lemma bytes_at_of_rdn : forall m (d : list byte) (P : Z),
  0 <= P -> P + Z.of_nat (length d) <= 2 ^ 64 ->
  OP.rdn s6a_segs m (zw P) (length d) = Some d -> asan_ubsan_agrees.Lib.Mem.bytes_at AsanW.AImg.asegs m P d.
Proof.
  intros m d. induction d as [|b d IH]; intros P H0 H1 H.
  - split; [lia|]. split; [cbn [length]; lia|]. intros i Hi. cbn [length] in Hi. lia.
  - cbn [length OP.rdn] in H.
    destruct (match m (zw P) with Some b0 => Some b0 | None => OP.seg_rom s6a_segs (zw P) end) as [b'|] eqn:E;
      [|discriminate].
    destruct (OP.rdn s6a_segs m (zw P + 1) (length d)) as [rest|] eqn:E2; [|discriminate].
    injection H as Hb Hd. subst b' rest.
    assert (S1 : (zw P + 1)%bv = zw (P + 1)) by (unfold zw; apply asan_ubsan_agrees.Lib.Mem.wa_succ).
    rewrite S1 in E2. cbn [length] in H1.
    pose proof (IH (P + 1) ltac:(lia) ltac:(lia) E2) as (_ & _ & IHb).
    split; [lia|]. split; [cbn [length]; lia|].
    intros i Hi. destruct i as [|i].
    + cbn [nth_error]. rewrite Z.add_0_r. exact E.
    + cbn [nth_error length] in *. replace (P + Z.of_nat (S i)) with (P + 1 + Z.of_nat i) by lia. apply IHb. lia.
Qed.

Lemma zb_bZ : forall d : list byte, CkAShadow.zb (map (fun b : byte => bv_unsigned b) d) = d.
Proof.
  intros d. unfold CkAShadow.zb. rewrite map_map. induction d as [|b d IH]; [reflexivity|].
  cbn [map]. rewrite IH. f_equal. apply stdpp.bitvector.definitions.Z_to_bv_bv_unsigned.
Qed.

Lemma bZ_bytes : forall d : list byte, Forall (fun b => 0 <= b < 256) (map (fun b : byte => bv_unsigned b) d).
Proof.
  intros d. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range _ b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

(* a mapped frame (D6U) is a kit stack range *)
Lemma stk_of_mapped : forall m lo n, 0 <= lo -> lo + n <= 2 ^ 64 -> mapped m lo n ->
  asan_ubsan_agrees.Lib.Frame.stk AsanW.AImg.asegs m lo (lo + n).
Proof.
  intros m lo n H0 H1 HM. split; [lia|]. split; [lia|]. intros a Ha.
  assert (M : m (asan_ubsan_agrees.Lib.Mem.wa a) <> None) by (apply HM; rewrite asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia; lia).
  split.
  - unfold wview. destruct (m (asan_ubsan_agrees.Lib.Mem.wa a)); [discriminate | contradiction].
  - unfold asan_ubsan_agrees.Lib.Mem.mrd. destruct (m (asan_ubsan_agrees.Lib.Mem.wa a)) as [b|]; [exists b; reflexivity | contradiction].
Qed.

(* ShadowA's shz (the buffer's shadow, a partial last granule allowed) is the kit's per-granule unpoisoned *)
Lemma unpoisoned_of_shz : forall m P len,
  0 <= P -> 1 <= len -> P + len <= 2 ^ 63 -> shz s6a_segs m P len -> asan_ubsan_agrees.LibA.Shadow.unpoisoned m P (P + len).
Proof.
  intros m P len HP Hl HT [r [Hr Hu]].
  destruct Hu as (_ & _ & Hu).
  pose proof (nshz_pos P len HP ltac:(lia)) as Hn.
  assert (NE : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). reflexivity. }
  split; [lia|]. split; [lia|].
  intros G _ HG1 HG2.
  set (i := G - P / 8).
  assert (Hi0 : 0 <= i) by (subst i; Z.div_mod_to_equations; lia).
  assert (HiN : i < Z.of_nat (nshz P len)) by (rewrite NE; subst i; Z.div_mod_to_equations; lia).
  assert (Hil : (Z.to_nat i < length (shz_bytes P len r))%nat).
  { unfold shz_bytes. rewrite length_app, repeat_length. cbn [length]. lia. }
  specialize (Hu (Z.to_nat i) Hil).
  assert (EA : shadow_of P + Z.of_nat (Z.to_nat i) = asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF + G).
  { unfold shadow_of, SHB, asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite Z2Nat.id by lia. rewrite Z.shiftr_div_pow2 by lia.
    change (2 ^ 3) with 8. subst i. lia. }
  rewrite EA in Hu. change s6a_segs with AsanW.AImg.asegs in Hu.
  rewrite (asan_ubsan_agrees.LibA.Shadow.mrd_no_image AsanW.AImg.asegs m AddrAU.img_hi (2 ^ 64) (asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF + G)) in Hu.
  2: { apply CkAShadow.no_image_asan. lia. }
  2: { unfold asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. split; [lia|]. Z.div_mod_to_equations. lia. }
  2: lia.
  2: lia.
  unfold shz_bytes in Hu.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (Nat.pred (nshz P len))) as [Hlt|Hge].
  - rewrite nth_error_app1 in Hu by (rewrite repeat_length; exact Hlt).
    rewrite nth_error_repeat in Hu by exact Hlt.
    exists (Z_to_bv 8 0). split; [exact Hu | left; apply asan_ubsan_agrees.LibA.Shadow.sval_zero].
  - rewrite nth_error_app2 in Hu by (rewrite repeat_length; exact Hge).
    rewrite repeat_length in Hu.
    assert (E : (Z.to_nat i - Nat.pred (nshz P len) = 0)%nat) by lia.
    rewrite E in Hu. cbn [nth_error] in Hu.
    exists (Z_to_bv 8 r). split; [exact Hu|].
    destruct Hr as [-> | (R1 & R2)]; [left; apply asan_ubsan_agrees.LibA.Shadow.sval_zero|].
    right. rewrite asan_ubsan_agrees.LibA.Shadow.sval_lit by lia.
    (* G is the range's last granule *)
    assert (HG : G = (P + len - 1) / 8) by (subst i; lia).
    split; [|lia]. rewrite HG. Z.div_mod_to_equations. lia.
Qed.

(* the kit's buffer read under the any-access footprint, from D6U's rdn fact and the layer's shz *)
Lemma kit_buf : forall m P (d : list byte),
  1 <= P -> P + Z.of_nat (length d) <= 2 ^ 63 ->
  OP.rdn s6a_segs m (zw P) (length d) = Some d ->
  (1 <= Z.of_nat (length d) -> shz s6a_segs m P (Z.of_nat (length d))) ->
  CkAShadow.ck_buf (fun _ _ => True) m P (map (fun b : byte => bv_unsigned b) d).
Proof.
  intros m P d H1 H2 Hrd Hsz. pose proof (length_map (fun b : byte => bv_unsigned b) d) as LM.
  apply CkBridgeC.ck_buf_any; rewrite ?LM; [lia | lia | | apply bZ_bytes | ].
  - rewrite zb_bZ. apply bytes_at_of_rdn; [lia | lia | exact Hrd].
  - destruct (Z.eq_dec (Z.of_nat (length d)) 0) as [E|E].
    + rewrite E, Z.add_0_r. apply asan_ubsan_agrees.LibA.Shadow.unpoisoned_nil. lia.
    + apply unpoisoned_of_shz; [lia | lia | lia | apply Hsz; lia].
Qed.

(* the crc tables' zero shadow (ShadowA's shz0) is the kit's ck_sh *)
Lemma shadow_bytes_of_shz0 : forall m T n k,
  0 <= T -> T < 2 ^ 63 -> nshz T n = k -> shz0 s6a_segs m T n ->
  asan_ubsan_agrees.LibA.Shadow.shadow_bytes m (asan_ubsan_agrees.Spec.AsanEmbed.shad T) (asan_ubsan_agrees.Spec.AsanEmbed.shad T + Z.of_nat k) (fun _ => 0).
Proof.
  intros m T n k H0 H1 E H. unfold shz0, asan_ubsan_agrees.Lib.Arr.u8ro in H. rewrite E in H.
  change s6a_segs with AsanW.AImg.asegs in H.
  assert (ES : shadow_of T = asan_ubsan_agrees.Spec.AsanEmbed.shad T)
    by (unfold shadow_of, asan_ubsan_agrees.Spec.AsanEmbed.shad, SHB, asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF; lia).
  rewrite ES in H.
  pose proof (asan_ubsan_agrees.LibA.Shadow.shadow_bytes_of_bytes_at AsanW.AImg.asegs m (asan_ubsan_agrees.Spec.AsanEmbed.shad T) (repeat (Z_to_bv 8 0) k)
                (fun _ => 0) H) as SB.
  rewrite repeat_length in SB. apply SB.
  - apply CkAShadow.no_image_asan. unfold asan_ubsan_agrees.Spec.AsanEmbed.shad, asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  - intros i Hi. apply nth_error_repeat. exact Hi.
Qed.

Lemma ck_sh_of_tabs : forall m, ck_tabs_shz0 m -> CkAShadow.ck_sh m.
Proof.
  intros m (A & B & C). unfold CkAShadow.ck_sh. split; [|split].
  - exact (shadow_bytes_of_shz0 m AddrAU.d_crc_table 1024 128 ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity) A).
  - exact (shadow_bytes_of_shz0 m AddrAU.d_crc_braid_table 4096 512 ltac:(lia) ltac:(lia)
             ltac:(vm_compute; reflexivity) B).
  - exact (shadow_bytes_of_shz0 m AddrAU.d_x2n_table 128 16 ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity) C).
Qed.

(* ShadowA's shbase_ok is the kit's two runtime cells (rt_got narrowed to the one .got slot in AU21e) *)
Lemma rt_of_shbase : forall m, shbase_ok s6a_segs m -> CkAShadow.rt_got m /\ CkAShadow.rt_shbase m.
Proof. intros m [G S]. split; [exact G | exact S]. Qed.

(** ** Back, from the kit's post to the layer's *)

(* the kit's frame facts give D6U's agree_out / growth over StackA's stk_out, and stk_shz0 holds again *)
Lemma post6a : forall (m m' : word -> option byte) (usp FR : Z),
  HIGHMEM_LO + FR <= usp -> usp <= 2 ^ 47 -> 0 < FR <= 4096 ->
  asan_ubsan_agrees.Lib.Frame.munch [(usp - FR, usp)] m m' -> asan_ubsan_agrees.Lib.Frame.stk AsanW.AImg.asegs m' (usp - FR) usp ->
  stk_shz0 s6a_segs m usp FR ->
  agree_out (stk_out usp FR) m m' /\ (forall x, m x <> None -> m' x <> None) /\ stk_shz0 s6a_segs m' usp FR.
Proof.
  intros m m' usp FR H1 H2 H3 MU ST SZ. pose proof H1 as H1'. unfold HIGHMEM_LO in H1'.
  split; [|split].
  - intros x Hx. apply MU. cbn [asan_ubsan_agrees.Lib.Frame.outside]. split; [|exact I].
    intro Hin. apply Hx. cbn [stk_out in_franges]. left. lia.
  - intros x Hx. pose proof (bv_unsigned_in_range 64 x) as BX. change (bv_modulus 64) with (2 ^ 64) in BX.
    destruct (Z.lt_ge_cases (bv_unsigned x) (usp - FR)) as [Lo|Hi];
      [|destruct (Z.lt_ge_cases (bv_unsigned x) usp) as [In|Up]].
    + rewrite MU; [exact Hx|]. cbn [asan_ubsan_agrees.Lib.Frame.outside]. split; [lia | exact I].
    + destruct ST as (_ & _ & S). destruct (S (bv_unsigned x) ltac:(lia)) as [_ (b & Hb)].
      rewrite (asan_ubsan_agrees.LibA.Shadow.mrd_no_image AsanW.AImg.asegs m' AddrAU.img_hi (2 ^ 64) (bv_unsigned x)) in Hb.
      2: { apply CkAShadow.no_image_asan. lia. }
      2: lia.
      2: lia.
      2: lia.
      unfold asan_ubsan_agrees.Lib.Mem.wa in Hb. rewrite stdpp.bitvector.definitions.Z_to_bv_bv_unsigned in Hb. congruence.
    + rewrite MU; [exact Hx|]. cbn [asan_ubsan_agrees.Lib.Frame.outside]. split; [lia | exact I].
  - unfold stk_shz0, shz0, asan_ubsan_agrees.Lib.Arr.u8ro in *. eapply asan_ubsan_agrees.Lib.Frame.bytes_at_transport; [exact SZ | exact MU |].
    cbn [asan_ubsan_agrees.Lib.Frame.disjoint_from]. split; [|exact I]. left. rewrite repeat_length.
    unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(* the kit's result register and callee-saved registers give D6U's register post *)
Lemma regs6a : forall (regs r : bvmap 5 word) (usp res : Z),
  reg_get regs 2 = zw usp -> OP.getr r 10 = Z_to_bv 64 res -> asan_ubsan_agrees.RefMemcpyLib.keeps_cs regs r ->
  reg_get r 10 = zw res /\ reg_get r 2 = zw usp
  /\ (forall k : reg, reg_in k ck_clob6a = false -> OP.getr r k = OP.getr regs k).
Proof.
  intros regs r usp res H2 R10 K. split; [|split].
  - rewrite getr_nz0 in R10 by reflexivity. exact R10.
  - pose proof (K 2%bv ltac:(cbn [asan_ubsan_agrees.RefMemcpyLib.callee_saved In]; right; left; reflexivity)) as K2. rewrite !getr_nz0 in K2 by reflexivity. rewrite K2. exact H2.
  - apply (CalleeKits6_free.frame_of_keeps asan_ubsan_agrees.RefMemcpyLib.callee_saved ck_clob6a regs r K). vm_compute. reflexivity.
Qed.

(** ** The model values *)

Lemma adler_ok_of_canon : forall a, asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.adler_canon a -> asan_ubsan_agrees.cks.CkMathAdler.adler_ok a.
Proof.
  intros a (H0 & Hl & Hh). unfold asan_ubsan_agrees.cks.CkMathAdler.adler_ok, asan_ubsan_agrees.cks.CkModel.lo16, asan_ubsan_agrees.cks.CkModel.hi16, asan_ubsan_agrees.cks.CkModel.BASE.
  unfold asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.lo16, asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.hi16, asan_ubsan_agrees.ZlibSpec.zmodel.ZChecksum.ABASE in *.
  change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia. rewrite Z.shiftr_div_pow2 by lia.
  rewrite <- asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.mod32_div16 by lia. lia.
Qed.
