(*                      (                   writer;                           item G;            AUB21/Ck6aNcF row): D17b/DUAU/Tr2/AUB21/Ck6aNcF.v =
   ADLER of the AU ZCL sub-laws (A:                                   ,                 ). 11-15 BOTH ROUTE: port_r4 +             (                  bundle; no report line) + retarget_r5 with             (no FIXED / REVIEW line: the text names no image value) of the unreplayed Both text                                                                 md5                                  (replay guard   ). PER-FUNCTION DIS COMPARE AU r2 pin twin vs the 11-15 Both asan-ubsan build (                                   ): adler32 EQUAL (3 instructions); adler32_z EQUAL up to addresses (705 instructions; its 4 differing low halves read the same targets on both: the .got slot of __asan_shadow_memory_dynamic_address, and one .rodata constant whose 8-byte VALUE is equal on both,                    ). DATA CHECK: the walk reads no image table; its one .rodata constant is byte-equal (above). TWO hand re-points, names / paths only: (1) as the A twin's (             ,                  ) and the placed AU CkA / AUB21 texts': 11-15 AU21e.LibA.Shadow ->       LibA.Shadow; (2) as AU Ck6aProofF's (            ): AImg.rng_aimg for the 11-15 CkAImg.rng_aimg (proof sentence). One proof-only     edit (        l.485 (2)): the whole-context lia closing Hk (`0 < Z.to_nat nblk` from LL and H16 only) runs after `clear - LL H16` (2.77 s u -> under 0.3 s u,       round ckn3 over      ). Statements as the Both text up to paths. PROVISIONAL (    ) over             's AU                  (           l.49); every other import is placed. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (g-residue        ask, G6: inflate's inf_leave calls adler32 with state->check, which need not be
   canonical): adler32 in the footprint form with NO canonical premise, same post as Ck6aStmtF.adler32_run6aF.
   The walk (Contracts.Adler.Combined.adler32_A) never needed it: only the last model step did. Here that step goes through
   adler32_z_model_exact, the kit's C model against InflateState.iadler32_upd for ANY adler value (each half starts
   below 2^16 < 2 * BASE, so the code's conditional subtracts and its NMAX block reductions are exact), and then
   pc-inflate's InflAdlerExact.iadler32_upd_spec. Ck6aStmtF / Ck6aProofF are unchanged. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Adler Require Combined.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZChecksum InflateState InflAdlerExact.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkMathAdler.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require MState Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAShadow. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAIface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require AdlA_closed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.   (*           re-point, as the A twin's (             ,                  ) and the placed AU CkA / AUB21 texts':       LibA.Shadow for the 11-15 AU21e.LibA.Shadow *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21 Require Import RegsEqv0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import CkBridgeA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import CkLayerA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aProofF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** * The kit's C model of adler32_z, exact for any adler value *)
Local Notation BASEk := asan_ubsan_agrees.cks.CkModel.BASE.

Lemma fold_raw_nc : forall bs a b, adler_fold (a, b) bs = asan_ubsan_agrees.ZlibSpec.zmodel.ZChecksum.adl_raw bs a b.
Proof. induction bs as [|x r IH]; intros a b; [reflexivity|]. cbn [adler_fold asan_ubsan_agrees.ZlibSpec.zmodel.ZChecksum.adl_raw fst snd]. apply IH. Qed.

Lemma addm_nc : forall u v u' v', u mod BASEk = u' mod BASEk -> v mod BASEk = v' mod BASEk ->
  (u + v) mod BASEk = (u' + v') mod BASEk.
Proof.
  intros u v u' v' H1 H2. rewrite (Z.add_mod u v), (Z.add_mod u' v') by (unfold asan_ubsan_agrees.cks.CkModel.BASE; lia). rewrite H1, H2. reflexivity.
Qed.

(* the running sums only matter mod BASE *)
Lemma fold_cong_nc : forall bs a b a' b', a mod BASEk = a' mod BASEk -> b mod BASEk = b' mod BASEk ->
  fst (adler_fold (a, b) bs) mod BASEk = fst (adler_fold (a', b') bs) mod BASEk
  /\ snd (adler_fold (a, b) bs) mod BASEk = snd (adler_fold (a', b') bs) mod BASEk.
Proof.
  induction bs as [|x r IH]; intros a b a' b' Ha Hb; [cbn [adler_fold fst snd]; split; assumption|].
  cbn [adler_fold fst snd].
  assert (E : (a + x) mod BASEk = (a' + x) mod BASEk) by (apply addm_nc; [exact Ha | reflexivity]).
  apply IH; [exact E | apply addm_nc; [exact Hb | exact E]].
Qed.

Lemma firstn_add_nc : forall {A} (k m : nat) (l : list A), firstn (k + m) l = firstn k l ++ firstn m (skipn k l).
Proof.
  induction k as [|k IH]; intros m l; [reflexivity|].
  destruct l as [|x l]; [cbn; destruct m; reflexivity|]. cbn. f_equal. apply IH.
Qed.

Lemma blocks_range_nc : forall n ab bs, 0 <= fst ab < BASEk -> 0 <= snd ab < BASEk ->
  0 <= fst (adler_blocks n ab bs) < BASEk /\ 0 <= snd (adler_blocks n ab bs) < BASEk.
Proof.
  induction n as [|n IH]; intros ab bs H1 H2; [split; assumption|].
  rewrite asan_ubsan_agrees.cks.CkMathAdler.adler_blocks_S_front. cbv zeta. apply IH; cbn [fst snd]; apply asan_ubsan_agrees.cks.CkMathAdler.mod_BASE_range.
Qed.

(* after one block both sums are reduced, whatever they started at *)
Lemma blocks_range_S_nc : forall n ab bs,
  0 <= fst (adler_blocks (S n) ab bs) < BASEk /\ 0 <= snd (adler_blocks (S n) ab bs) < BASEk.
Proof.
  intros n ab bs. rewrite asan_ubsan_agrees.cks.CkMathAdler.adler_blocks_S_front. cbv zeta.
  apply blocks_range_nc; cbn [fst snd]; apply asan_ubsan_agrees.cks.CkMathAdler.mod_BASE_range.
Qed.

(* the block loop is the plain fold mod BASE, whatever the sums started at *)
Lemma blocks_cong_nc : forall n ab bs,
  fst (adler_blocks n ab bs) mod BASEk = fst (adler_fold ab (firstn (n * Z.to_nat NMAX) bs)) mod BASEk
  /\ snd (adler_blocks n ab bs) mod BASEk = snd (adler_fold ab (firstn (n * Z.to_nat NMAX) bs)) mod BASEk.
Proof.
  induction n as [|n IH]; intros ab bs; [cbn; split; reflexivity|].
  rewrite asan_ubsan_agrees.cks.CkMathAdler.adler_blocks_S_front. cbv zeta.
  replace (S n * Z.to_nat NMAX)%nat with (Z.to_nat NMAX + n * Z.to_nat NMAX)%nat by lia.
  rewrite firstn_add_nc, adler_fold_app.
  destruct (adler_fold ab (firstn (Z.to_nat NMAX) bs)) as [a1 b1]. cbn [fst snd].
  destruct (IH (a1 mod BASEk, b1 mod BASEk) (skipn (Z.to_nat NMAX) bs)) as [I1 I2].
  destruct (fold_cong_nc (firstn (n * Z.to_nat NMAX) (skipn (Z.to_nat NMAX) bs)) (a1 mod BASEk) (b1 mod BASEk) a1 b1
              (Z.mod_mod a1 BASEk ltac:(unfold asan_ubsan_agrees.cks.CkModel.BASE; lia)) (Z.mod_mod b1 BASEk ltac:(unfold asan_ubsan_agrees.cks.CkModel.BASE; lia)))
    as [C1 C2].
  split; [rewrite I1; exact C1 | rewrite I2; exact C2].
Qed.

Lemma csub_if_nc : forall z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.csub z = (if 65520 <? z then z - 65521 else z).
Proof.
  intros z. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.csub, BASEk. destruct (Z.leb_spec 65521 z), (Z.ltb_spec 65520 z); lia || reflexivity.
Qed.

Theorem adler32_z_model_exact : forall adler bs, 0 <= adler -> Forall (fun b => 0 <= b < 256) bs ->
  adler32_z_model adler bs = asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iadler32_upd adler bs.
Proof.
  intros adler bs Ha Hbs.
  assert (EL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.lo16 adler = adler mod 2 ^ 16).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.lo16. change 65535 with (Z.ones 16). apply Z.land_ones; lia. }
  assert (EH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.hi16 adler = (adler mod 2 ^ 32) / 2 ^ 16).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.hi16. change 65535 with (Z.ones 16). rewrite Z.land_ones, Z.shiftr_div_pow2 by lia.
    rewrite asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.mod32_div16 by lia. reflexivity. }
  assert (COMB : forall x y, adler_comb x y = Z.lor (y * 2 ^ 16) x).
  { intros x y. unfold adler_comb. rewrite Z.shiftl_mul_pow2 by lia. apply Z.lor_comm. }
  pose proof (asan_ubsan_agrees.cks.CkMathAdler.lo16_range adler) as R1. pose proof (asan_ubsan_agrees.cks.CkMathAdler.hi16_range adler) as R2.
  unfold adler32_z_model.
  destruct bs as [|x [|y r]].
  - (* no byte: the < 16 path, nothing summed *)
    unfold asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iadler32_upd. rewrite <- EL, <- EH. cbv zeta.
    replace (Zlen (@nil Z) =? 1) with false by reflexivity. replace (Zlen (@nil Z) <? 16) with true by reflexivity.
    cbn [adler_fold asan_ubsan_agrees.ZlibSpec.zmodel.ZChecksum.adl_raw fst snd].
    rewrite asan_ubsan_agrees.cks.CkMathAdler.csub_mod by (unfold asan_ubsan_agrees.cks.CkModel.BASE; lia). rewrite COMB. unfold asan_ubsan_agrees.cks.CkModel.BASE, asan_ubsan_agrees.ZlibSpec.zmodel.ZChecksum.ABASE. reflexivity.
  - (* one byte: two conditional subtracts on both sides *)
    unfold asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iadler32_upd. rewrite <- EL, <- EH.
    inversion Hbs as [|? ? Hx _]; subst.
    cbv zeta. replace (Zlen [x] =? 1) with true by reflexivity.
    cbn [hd]. rewrite (Z.mod_small x (2 ^ 8)) by lia.
    rewrite !csub_if_nc, COMB, (Z.add_comm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.hi16 adler)). reflexivity.
  - (* two or more bytes: the plain sums, reduced once at the end *)
    change (asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iadler32_upd adler (x :: y :: r))
      with (let (A, B) := asan_ubsan_agrees.ZlibSpec.zmodel.ZChecksum.adl_raw (x :: y :: r) (adler mod 2 ^ 16) ((adler mod 2 ^ 32) / 2 ^ 16) in
            Z.lor ((B mod asan_ubsan_agrees.ZlibSpec.zmodel.ZChecksum.ABASE) * 2 ^ 16) (A mod asan_ubsan_agrees.ZlibSpec.zmodel.ZChecksum.ABASE)).
    rewrite <- EL, <- EH.
    assert (NE1 : Zlen (x :: y :: r) <> 1) by (unfold Zlen; cbn [length]; lia).
    set (bs := x :: y :: r) in *. clearbody bs.
    set (a0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.lo16 adler) in *. set (b0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.hi16 adler) in *. clearbody a0 b0.
    rewrite <- fold_raw_nc. cbv beta iota zeta.
    pose proof (asan_ubsan_agrees.cks.CkMathAdler.adler_fold_fst_bound bs a0 b0 ltac:(lia) Hbs) as FB.
    destruct (adler_fold (a0, b0) bs) as [A B] eqn:EF. cbv beta iota.
    cbn [fst] in FB.
    change asan_ubsan_agrees.ZlibSpec.zmodel.ZChecksum.ABASE with 65521. rewrite <- COMB.
    replace (Zlen bs =? 1) with false by (symmetry; apply Z.eqb_neq; exact NE1).
    destruct (Z.ltb_spec (Zlen bs) 16) as [H16|H16].
    + (* < 16 *)
      cbn [fst snd]. rewrite asan_ubsan_agrees.cks.CkMathAdler.csub_mod by (unfold asan_ubsan_agrees.cks.CkModel.BASE; lia). reflexivity.
    + (* NMAX blocks, then the rest *)
      cbv beta iota.
      set (nblk := Zlen bs / NMAX).
      assert (Hn : 0 <= nblk) by (subst nblk; apply Z.div_pos; unfold NMAX, Zlen in *; lia).
      replace (Z.to_nat (NMAX * nblk)) with (Z.to_nat nblk * Z.to_nat NMAX)%nat by (unfold NMAX in *; lia).
      set (k := (Z.to_nat nblk * Z.to_nat NMAX)%nat).
      destruct (blocks_cong_nc (Z.to_nat nblk) (a0, b0) bs) as [K1 K2]. fold k in K1, K2.
      destruct (skipn k bs) as [|z r'] eqn:Hrest; cbv beta iota.
      * (* the blocks covered everything *)
        assert (Hall : firstn k bs = bs) by (rewrite <- (firstn_skipn k bs) at 2; rewrite Hrest, app_nil_r; reflexivity).
        rewrite Hall, EF in K1, K2. cbn [fst snd] in K1, K2.
        assert (Hk : (0 < Z.to_nat nblk)%nat).
        { pose proof (f_equal (@length Z) Hrest) as LL. rewrite length_skipn in LL. cbn [length] in LL.
          unfold k in LL. change (Z.to_nat NMAX) with 5552%nat in LL. unfold Zlen in H16. clear - LL H16. lia. }
        assert (Q : 0 <= fst (adler_blocks (Z.to_nat nblk) (a0, b0) bs) < asan_ubsan_agrees.cks.CkModel.BASE
                    /\ 0 <= snd (adler_blocks (Z.to_nat nblk) (a0, b0) bs) < asan_ubsan_agrees.cks.CkModel.BASE).
        { destruct (Z.to_nat nblk) as [|n1] eqn:E1; [lia | apply blocks_range_S_nc]. }
        rewrite <- (Z.mod_small (fst (adler_blocks (Z.to_nat nblk) (a0, b0) bs)) asan_ubsan_agrees.cks.CkModel.BASE) by exact (proj1 Q).
        rewrite <- (Z.mod_small (snd (adler_blocks (Z.to_nat nblk) (a0, b0) bs)) asan_ubsan_agrees.cks.CkModel.BASE) by exact (proj2 Q).
        rewrite K1, K2. unfold asan_ubsan_agrees.cks.CkModel.BASE. reflexivity.
      * (* a short rest after the blocks *)
        rewrite <- Hrest.
        destruct (adler_blocks (Z.to_nat nblk) (a0, b0) bs) as [a1 b1] eqn:EB.
        rewrite ?EB in K1, K2. cbn [fst snd] in K1, K2.
        destruct (adler_fold (a0, b0) (firstn k bs)) as [c1 d1] eqn:EC.
        rewrite ?EC in K1, K2. cbn [fst snd] in K1, K2.
        destruct (fold_cong_nc (skipn k bs) a1 b1 c1 d1 K1 K2) as [C1 C2].
        assert (EF' : adler_fold (c1, d1) (skipn k bs) = (A, B)).
        { rewrite <- EC, <- adler_fold_app, firstn_skipn. exact EF. }
        rewrite EF' in C1, C2. cbn [fst snd] in C1, C2. rewrite C1, C2. unfold asan_ubsan_agrees.cks.CkModel.BASE. reflexivity.
Qed.

Section FXG. Context {fx : OP.FPState}.

(** * adler32(adler, P, len) in the footprint form, any adler value *)
Definition adler32_run6aF_nc : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (regs : bvmap 5 word) (adler P : Z) (d : list byte) (usp : Z)
         (ra : word),
    rdn s6a_segs mem (zw P) (length d) = Some d ->
    0 <= adler < 2 ^ 64 -> 1 <= P -> Z.of_nat (length d) < 2 ^ 32 ->
    HIGHMEM_LO + ADLER_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - ADLER_FR6A) ADLER_FR6A ->
    amem_rng P (Z.of_nat (length d)) -> (P + Z.of_nat (length d) <= usp - ADLER_FR6A \/ usp <= P) ->
    asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> stk_shz0 s6a_segs mem usp ADLER_FR6A ->
    (1 <= Z.of_nat (length d) -> shz s6a_segs mem P (Z.of_nat (length d))) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw adler -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    rng RNG IMG6A_RLO IMG6A_RLEN -> rng RNG (usp - ADLER_FR6A) ADLER_FR6A -> rng RNG P (Z.of_nat (length d)) ->
    (1 <= Z.of_nat (length d) -> rng RNG (shadow_of P) (Z.of_nat (nshz P (Z.of_nat (length d))))) ->
    exists regs' mem',
      asan_ubsan_agrees.LibA.ExecF.mstepsF s6a_segs RNG (mkst regs (zw A6A_ADLER32) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (adler32_z_spec adler P d)
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp ADLER_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp ADLER_FR6A.

(* Ck6aProofF.adler32_run6aF_ok's proof with the last model step through adler32_z_model_exact *)
Theorem adler32_run6aF_nc_ok : adler32_run6aF_nc.
Proof.
  unfold adler32_run6aF_nc.
  intros RNG mem regs adler P d usp ra Hrd Ha HP Hl32 Hs1 Hs2 Hmap HAM Hbuf MI SB SZ0 SZB Hret H1 H2 H10 H11 H12
         FI FK FB FBs.
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, ADLER_FR6A in Hs1'. pose proof Hbuf as Hbuf'. unfold ADLER_FR6A in Hbuf'.
  pose proof HAM as HAM'. unfold amem_rng, SHB, HIGHMEM_LO in HAM'. unfold ADLER_FR6A in FK.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply asan_ubsan_agrees.Lib.Mem.wa_unsigned; lia).
  assert (LB : length (map (fun b : byte => bv_unsigned b) d) = length d) by apply length_map.
  destruct (rt_of_shbase mem SB) as [GOT SHB].
  pose proof (stk_of_mapped mem (usp - 176) 176 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 176 + 176) with usp in ST by lia.
  pose proof (Ck6aProofF.kit_bufF RNG mem P d HP ltac:(lia) Hrd SZB FB FBs) as CB.
  pose proof (Contracts.Adler.Combined.adler32_A RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 176) adler P (Z.of_nat (length d))
                (map (fun b : byte => bv_unsigned b) d)
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_ADLER32Z_STACK; lia)
                ltac:(unfold asan_ubsan_agrees.LibA.Shadow.KHIGH; lia) GOT SHB H10 Ha H11 HP ltac:(rewrite LB, SP; lia) H12 ltac:(lia)
                ltac:(rewrite LB; apply Z.mod_small; lia) CB) as K.
  unfold AImg.rng_aimg in K.   (*           re-point, as AU Ck6aProofF's (            ): AImg.rng_aimg for the 11-15 CkAImg.rng_aimg *)
  specialize (K FI ltac:(rewrite SP; replace (usp - (usp - 176)) with 176 by lia; exact FK)).
  destruct (Ck6aProofF.finish_frame6aF 176 regs AddrAU.f_adler32 mem _ _ usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & E10 & REST).
  exists r, m'. split; [exact RUN|]. split; [|exact REST].
  rewrite E10. f_equal.
  rewrite (adler32_z_model_exact adler _ ltac:(lia) (bZ_bytes d)).
  apply asan_ubsan_agrees.ZlibSpec.zmodel.InflAdlerExact.iadler32_upd_spec. lia.
Qed.

End FXG.
