(*            (shared C5               , rules                ):                                  ,                 11-15 text                                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                     1 border Require(s) re-pointed at the twin's D17b/ texts, 8 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zi/A_isyncSearchA.v (mmap-port (               ),           ;             's marker
                                                  , unit-d's stop line): the both RE-WALK of DUA/Zi/A_isyncSearchA.v.
   The both inflateSync (at its f_inflateSync entry, both listing l.120795-      ) runs the input search at + 0x368 .. + 0x4a8 with
   other registers (s5 = the shadow base, s4 = S, a5 / a4 / t0 the shadow addresses of next_in / avail_in / have),
   no spill (S stays in s4), and three UBSan checks the template does not have: next_in not NULL before the loop,
   next_in + n without wrap, and the pointer-arithmetic NULL rule on next_in + n (all to `unimp` at + 0x63c). The
   head [isync_searchA] is RE-STATED (OLD / NEW row to             ): pc + 0x368, no SB placement / spill premise, one
   premise more `0 < |input| -> 0 < next_in`, the exits at + 0x5fc (got <> 4, a1 = -3) and + 0x4a8 (got = 4, with
   s2 / s9 / s10 for the found path). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.   (* sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiSyncLemP.   (* the image-free model lemmas, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncLoopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF.   (* shb_off *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* the shadow address of a = B + 8 k, for any B >= 0 (no alignment) *)
Local Ltac sh_atu E X a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; subst X; rewrite !Z.shiftr_div_pow2 by lia;
        change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendF.shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

(** the first k shadow bytes of a zero-shadowed range *)
Lemma shz0_prefixI : forall segs (m : mem) P len k, 0 <= P -> 8 * Z.of_nat k <= len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 segs m P len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro segs m (Z.shiftr P 3 + 2147450880) (repeat (Z_to_bv 8 0) k).
Proof.
  intros segs m P len k HP HK H. unfold shz0, u8ro, shadow_of, SHB in *.
  assert (NK : (k <= nshz P len)%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  replace (nshz P len) with (k + (nshz P len - k))%nat in H by lia.
  rewrite repeat_app in H. apply bytes_at_app in H. exact (proj1 H).
Qed.

Lemma nshz_alI : forall P len, P mod 8 = 0 -> 0 <= P -> len mod 8 = 0 -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len HP HP0 HL HL0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  f_equal. Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_litI : forall x, 0 <= x < 2^32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

(** a 4-byte cell keeps its bytes under a value with the same low 32 bits *)
Lemma le4_recastI : forall (x : word) v, bv_unsigned x mod 2^32 = v mod 2^32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4 x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4 (Z_to_bv 64 v).
Proof.
  intros x v E. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned x) 32) by lia. rewrite E.
  rewrite (Z_to_le_bytes_mod 4 v 32) by lia. symmetry. apply (Z_to_le_bytes_mod 4 v 64). lia.
Qed.

Lemma rw_C4_recastI : forall segs (m : mem) a (x : word) v, bv_unsigned x mod 2^32 = v mod 2^32 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 x] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 v)].
Proof.
  intros segs m a x v E H. unfold rw_cells, cells_at in *. cbn [cells_bytes cbytes] in *.
  rewrite <- (le4_recastI x v E). exact H.
Qed.

(** have's word, loaded with lw, keeps its low 32 bits *)
Lemma sx32_modI : forall G, 0 <= G < 2^32 -> bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 G)) mod 2^32 = G mod 2^32.
Proof.
  intros G HG. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.zext_sx32 G HG) as E. change 4294967295 with (Z.ones 32) in E.
  rewrite Z.land_ones in E by lia. rewrite E. rewrite (Z.mod_small G) by lia. reflexivity.
Qed.

(** the resumed count's `got > 3` test (lw, then bltu against 3): the sign extension does not matter *)
Lemma sx32_ge4I : forall g, 0 <= g < 2^32 -> (4 <= bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 g)) <-> 4 <= g).
Proof.
  intros g Hg. unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_half_modulus. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648.
  rewrite (Z.mod_small g) by lia. destruct (Z_lt_le_dec g 2147483648) as [Hs|Hs]; split; intros H; Z.div_mod_to_equations; lia.
Qed.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
Section SearchA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** the both input search, + 0x368 .. + 0x4a8 / + 0x5fc (both listing; the template's + 0x37c .. + 0x49c / + 0x61c):
      next_in's and avail_in's shadow, have's shadow (t0) and have, avail_in; when there is input and got < 4, UBSan's
      NULL test of next_in (to `unimp`), t4 := ~next_in and the search loop (A_isyncLoopA.isearch_loopA); then at
      + 0x430 have := got, avail_in -= n, UBSan's two pointer checks of next_in + n (to `unimp`), next_in += n,
      total_in += n (s2 = &total_in, s9 = its shadow address, s10 = the new total_in), and on got <> 4 the -3 exit to
      the epilogue at + 0x5fc, on got = 4 the found path at + 0x4a8. a0 = strm, a1 = &avail_in, a4 = its shadow
      address, s4 = S, s5 = the shadow base (the entry's). No spill: the both code keeps S in s4 *)
  Definition isync_searchA : Prop :=
    forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (S pv inp tin g SB : Z) (input : list Z)
           (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
      (* placement *)
      S mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> 0 < S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 -> 0 < pv -> (pv + 112 <= S \/ S + 7176 <= pv) ->
      (* the cells *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz inp)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input))] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz tin)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 156) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz g)] ->
      0 <= g < 2 ^ 32 -> 0 <= tin < 2 ^ 64 ->
      (* the shadow *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
      (* the input *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m inp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes input) -> Forall (fun b => 0 <= b < 256) input -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input < 2 ^ 32 ->
      0 <= inp /\ inp + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input <= 2 ^ 47 ->
      (0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m inp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input)) ->
      (0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input -> 0 < inp) ->
      (* the footprint *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 897 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 24 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 3 ->
      (0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG inp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input)) ->
      (0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of inp) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz inp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input)))) ->
      (* the continuations *)
      (forall (mX : mem) (G N : Z) (y5 y6 y7 y9 y12 y13 y14 y15 y16 y17 y18 y25 y26 y28 y29 y30 y31 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S + 156, S + 160); (pv, pv + 24)] m mX -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m mX -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateSync.syncsearch_loop input g 0 = (G, N) -> 0 <= N <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input -> G <> 4 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (S + 156) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz G)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (inp + N))] ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (pv + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input - N))] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (pv + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (tin + N))] ->
         Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 y9 (wz pv) (wz (-3)) y12 y13 y14 y15 y16 y17 y18 x19 (wz S)
                    (wz 2147450880) x22 x23 x24 y25 y26 x27 y28 y29 y30 y31)
               FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x5fc))) fc None mX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
      (forall (mX : mem) (N : Z) (y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S + 156, S + 160); (pv, pv + 24)] m mX -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m mX -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateSync.syncsearch_loop input g 0 = (4, N) -> 0 <= N <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (S + 156) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz 4)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (inp + N))] ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (pv + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength input - N))] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX (pv + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (tin + N))] ->
         (* the found path reads these three: s2 = &total_in, s9 = its shadow address, s10 = the new total_in *)
         Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 y9 (wz pv) y11 y12 y13 y14 y15 y16 y17 (wz (pv + 16)) x19 (wz S)
                    (wz 2147450880) x22 x23 x24 (wz (Z.shiftr (pv + 16) 3 + 2147450880)) (wz (tin + N)) x27
                    y28 y29 y30 y31)
               FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x4a8))) fc None mX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz (pv + 8)) x12 x13
                 (wz (Z.shiftr (pv + 8) 3 + 2147450880)) x15 x16 x17 x18 x19 (wz S) (wz 2147450880) x22 x23 x24 x25
                 x26 x27 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x368))) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  Lemma isync_searchA_ok : isync_searchA.
  Proof.
    unfold isync_searchA.
    intros RNG FR fc Q m S pv inp tin g SB input
      x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      MI S16 SM S0 PM P0 APS CNI CAI CTI CHV RG RT SZS PZS INB INR INL INA INSH IN0
      RS RSS RP RPS RIN RINS K3 K4.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, PM.
    unfold shz0 in SZS. rewrite (nshz_alI S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    apply (shz0_prefixI psegs m pv 112 3) in PZS; [| lia| cbn; lia].
    unfold shadow_of, SHB in SZS, RSS, RPS.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 3 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    set (SVP := Z.shiftr pv 3 + 2147450880) in *.
    assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
    assert (NL0 : 0 <= ZIface.zlength input) by (unfold ZIface.zlength; lia).
    pose proof (munch_refl [(S + 156, S + 160); (pv, pv + 24)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* srl a5,a0,3 ; add a5,a5,s5 ; lbu a2,0(a5) (next_in's shadow) ; bnez *)
    zstep. zstep. sh_atu ESVP SVP pv 0. sh_rd PZS 0. zstep. zstep. if_false.
    (* lb a2,0(a4) (avail_in's shadow) ; ld a6,0(a0) next_in ; bnez *)
    sh_atu ESVP SVP (pv + 8) 1. sh_rd PZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. zstep. if_false.
    (* add a2,s4,156 ; srl t0,a2,3 ; add t0,t0,s5 ; lb a3,0(t0) (have's shadow) ; lwu t2,0(a1) avail_in ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 156) 19. sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia.
    zstep. zstep. if_false.
    (* lw a7,0(a2) have ; beqz t2 *)
    zstep. zstep. rewrite (zx32_litI (ZIface.zlength input)) by lia.
    (* + 0x430, where the three paths meet: (G, N) = the search from g *)
    assert (TAIL : forall (G N : Z) (y6 y9 y13 y17 y28 y29 y30 y31 : word),
      InflateSync.syncsearch_loop input g 0 = (G, N) -> 0 <= N <= ZIface.zlength input -> 0 <= G < 2 ^ 32 ->
      y17 = sx32 (wz G) -> y6 = wz N ->
      evtF psegs RNG Q
        (MS (mkR x1 (wz SB) x3 x4 (wz (SVS + 19)) y6 (wz (ZIface.zlength input)) x8 y9 (wz pv) (wz (pv + 8))
                 (wz (S + 156)) y13 (wz (SVP + 1)) (wz SVP) (wz inp) y17 x18 x19 (wz S) (wz 2147450880) x22 x23 x24 x25
                 x26 x27 y28 y29 y30 y31)
            FR (Z_to_bv 64 (addr! (AddrAU.f_inflateSync + 0x430))) fc None m (seg_rom psegs))).
    { intros G N y6 y9 y13 y17 y28 y29 y30 y31 ESS RN RGG E17 E6. subst y17 y6.
      (* lb a3,0(t0) ; bnez ; sw a7,0(a2) (have := got) *)
      sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep.
      (* lb a2,0(a4) ; bnez *)
      sh_rd PZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
      (* lw a2,0(a1) ; sll a3,t1,32 ; srl s10,a3,32 ; subw a3,a2,t1 ; add a2,a6,s10 ; sw a3,0(a1) (avail_in -= n) *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.land32_small N) by lia.
      (* bltu a2,a6: next_in + n does not wrap *)
      zstep. unfold bv_ltu. rewrite ?unsigned_lit by lia. brF_f K0. clear K0.
      (* snez a1,a6 ; seqz a3,a2 ; xor a1,a1,a3 ; beqz a1: next_in <> NULL, or next_in + n = NULL *)
      zstep. zstep. zstep. zstep.
      assert (EX : Z.lxor (Z.b2z (0 <? inp)) (Z.b2z (inp + N <? 1)) = 1).
      { destruct (Z.eq_dec inp 0) as [I0|I0].
        - assert (N0 : N = 0)
            by (destruct (Z_lt_le_dec 0 (ZIface.zlength input)) as [LP|LP]; [pose proof (IN0 LP); lia| lia]).
          subst inp N. reflexivity.
        - rewrite (proj2 (Z.ltb_lt 0 inp)) by lia. rewrite (proj2 (Z.ltb_ge (inp + N) 1)) by lia. reflexivity. }
      rewrite EX. brF_f K0. clear K0.
      (* lbu a1,0(a5) ; bnez ; sd a2,0(a0) (next_in += n) *)
      sh_rd PZS 0. zstep. zstep. if_false. zstep.
      (* add s2,a0,16 ; srl s9,s2,3 ; add s9,s9,s5 ; lbu a1,0(s9) (total_in's shadow) ; bnez *)
      zstep. zstep. zstep. sh_atu ESVP SVP (pv + 16) 2. sh_rd PZS 2. zstep. zstep. if_false.
      (* ld a1,0(s2) ; sext.w a7,a7 ; add s10,a1,s10 ; li a1,4 ; sd s10,0(s2) (total_in += n) ; bne a7,a1 *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.land32_small N) in CNI, CTI by lia.
      apply (rw_C4_recastI _ _ _ _ (ZIface.zlength input - N) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.avail_sub_mod _ _ RN INL)) in CAI.
      apply (rw_C4_recastI _ _ _ _ G (sx32_modI G RGG)) in CHV.
      if_cases KG4; zify_cond KG4.
      - (* got <> 4 (bne taken): li a1,-3 ; j + 0x5fc *)
        assert (G4 : G <> 4) by (intros E; apply KG4; rewrite E; reflexivity).
        zstep. zstep. apply evtF_done.
        eapply K3; [exact MU| exact WM| exact MI| exact ESS| exact RN| exact G4| exact CHV| exact CNI| exact CAI
                   | exact CTI].
      - (* got = 4: on to the found path *)
        assert (EG4 : G = 4) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.got_eq4 G RGG KG4). subst G.
        apply evtF_done.
        rewrite ?(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.land32_small N) by lia.
        replace (SVP + 2) with (Z.shiftr (pv + 16) 3 + 2147450880)
          by (pose proof ESVP as E'; unfold id in E'; subst SVP; rewrite !Z.shiftr_div_pow2 by lia;
              change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        eapply K4; [exact MU| exact WM| exact MI| exact ESS| exact RN| exact CHV| exact CNI| exact CAI| exact CTI]. }
    if_cases KL; zify_cond KL.
    { (* no input: li t1,0, to + 0x430 *)
      assert (EL : input = []) by (destruct input; [reflexivity| unfold ZIface.zlength in *; cbn [length] in *; lia]).
      zstep. eapply (TAIL g 0); [rewrite EL; reflexivity| lia| lia| reflexivity| reflexivity]. }
    (* li a3,4 ; bgeu a7,a3 (got >= 4: nothing to search) *)
    zstep. zstep. if_cases KG; zify_cond KG.
    { (* got >= 4: li t1,0, to + 0x430, nothing read *)
      assert (G4 : 4 <= g) by (apply (proj1 (sx32_ge4I g RG)); lia).
      destruct input as [|b rest] eqn:EI; [exfalso; unfold ZIface.zlength in KL; cbn [length Z.of_nat] in KL; lia|].
      zstep.
      eapply (TAIL g 0); [cbn [InflateSync.syncsearch_loop]; rewrite (proj2 (Z.ltb_ge g 4)) by lia; reflexivity
                         | lia| lia| reflexivity| reflexivity]. }
    assert (G3 : g <= 3) by (destruct (Z_lt_le_dec g 4) as [Hl|Hl]; [lia| exfalso; apply (proj2 (sx32_ge4I g RG)) in Hl; lia]).
    rewrite (Stdio_pure.sx32_small g) by lia.
    pose proof (IN0 ltac:(lia)) as INP.
    (* beqz a6: next_in is not NULL *)
    zstep. brF_f K0. clear K0.
    (* li t1,0 ; li t3,0 ; not t4,a6 ; li t5,4, then the search loop at + 0x3c0 *)
    zstep. zstep. zstep. rewrite ?(lxor_ones64 inp) by lia. zstep.
    assert (T4 : bv_unsigned (wz (18446744073709551615 - inp)) = 2 ^ 64 - 1 - inp)
      by (rewrite unsigned_lit by lia; lia).
    eapply (A_isyncLoopA.isearch_loopA) with (m := m) (inp := inp) (input := input) (j := 0) (g := g);
      try (first [exact INB| exact INR| exact INL| exact INSH| exact INA| exact RIN| exact RINS| exact T4]);
      [reflexivity| lia| lia| ].
    intros G N y9 y13 y31 ESS. change (skipn (Z.to_nat 0) input) with input in ESS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.ss_loop_range _ _ _ _ _ ESS ltac:(lia)) as (RGG & RNN).
    eapply (TAIL G N).
    - exact ESS.
    - clear - RNN. lia.
    - clear - RGG. lia.
    - rewrite (Stdio_pure.sx32_small G) by (clear - RGG; lia). reflexivity.
    - reflexivity.
  Qed.
End SearchA.
