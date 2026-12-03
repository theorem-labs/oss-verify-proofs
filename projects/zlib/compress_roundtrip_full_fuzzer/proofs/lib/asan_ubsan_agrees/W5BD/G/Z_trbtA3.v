(* W5BD clone (                         ,                       ): W5BR/G/Z_trbtA3.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA3.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA3.v from live:BOBB/Z_trbtA3.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 668dfe80c25f2752359e5e4ebe4549c6 *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BuildTreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenBitlenModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.

Definition Z_PQDOWNHEAP : Z := (symaddr Symbols.AsanUbsan.s_pqdownheap).
Definition PQ_TRAP : Z := (symaddr (Symbols.AsanUbsan.s_pqdownheap + 0x458)%Z).
Definition PQ_HEAD : Z := (symaddr (Symbols.AsanUbsan.s_pqdownheap + 0x118)%Z).
Definition PQ_CMP : Z := (symaddr (Symbols.AsanUbsan.s_pqdownheap + 0x244)%Z).
Definition PQ_CONT : Z := (symaddr (Symbols.AsanUbsan.s_pqdownheap + 0x300)%Z).
Definition PQ_FIN : Z := (symaddr (Symbols.AsanUbsan.s_pqdownheap + 0x400)%Z).
Definition PQ_FIN2 : Z := (symaddr (Symbols.AsanUbsan.s_pqdownheap + 0x408)%Z).
Definition Z_PQ_STACK : Z := 96.

Ltac h32_store ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u32arr_store_ok bosegs _ A (av32 a n) idx (wa (A + 4 * idx)) ARR ltac:(rewrite av32_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le4 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av32_write bosegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      replace (A + 4 * idx) with E in ARR' by lia;
      let LN := fresh "L32" in pose proof (av32_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNH" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Ltac decide_bools :=
  repeat match goal with
  | |- context [?a <? ?b] => first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia]
  | |- context [?a <=? ?b] => first [rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia]
  | |- context [?a =? ?b] => first [rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia]
  end; cbn [andb orb negb].

Lemma hz17 : forall T, 0 < T -> Z.b2z (0 <? T) = 1.
Proof. intros T H. rewrite (proj2 (Z.ltb_lt 0 T) H). reflexivity. Qed.
Lemma hz28 : forall T q, 0 < T -> q mod 2 = 0 -> Z.land (Z.b2z (0 <? T)) (Z.b2z (Z.land q 1 <? 1)) = 1.
Proof. intros T q H Hq. rewrite (proj2 (Z.ltb_lt 0 T) H). rewrite (land1_mod2 q Hq). reflexivity. Qed.
Lemma hz29 : forall T q i, 0 < T -> 0 < q -> T <= q -> 0 <= i < 2^63 ->
  Z.land (Z.lxor (Z.b2z (0 <? T)) (Z.b2z (q <? 1))) (Z.lxor (Z.lxor (Z.b2z (q <? T)) (Z.b2z (Z.lxor i 9223372036854775808 <? 9223372036854775808))) 1) = 1.
Proof. intros T q i HT Hq HTq Hi. rewrite xor_guard by lia. rewrite xor_guard_idx by lia. reflexivity. Qed.

Definition fuel_ok (f : nat) (j HL : Z) : Prop := HL < j * 2 ^ Z.of_nat f.
Lemma fuel_ok_0 : forall j HL, fuel_ok 0 j HL -> HL < j.
Proof. unfold fuel_ok. intros j HL H. change (2 ^ Z.of_nat 0) with 1 in H. lia. Qed.
Lemma fuel_ok_S : forall f j j' HL, fuel_ok (S f) j HL -> 2 * j <= j' -> 0 < j -> fuel_ok f j' HL.
Proof.
  unfold fuel_ok. intros f j j' HL H Hj Hp. rewrite Nat2Z.inj_succ, Z.pow_succ_r in H by lia.
  assert (0 < 2 ^ Z.of_nat f) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.
Lemma pq_out : forall f X t v k j, ds_heap_len X < j -> pqdownheap_loop f X t v k j = (X, k).
Proof. intros [|f] X t v k j H; [reflexivity|]. cbn [pqdownheap_loop]. rewrite (proj2 (Z.leb_gt _ _) H). reflexivity. Qed.
Lemma pqdownheap_flat : forall s t FC DL HP HL HM DP BC OL SL MC k,
  pqdownheap (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t k
  = heap_set (fst (pqdownheap_loop 32 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t (arr_get HP k) k (k * 2)))
             (snd (pqdownheap_loop 32 (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t (arr_get HP k) k (k * 2))) (arr_get HP k).
Proof.
  intros. unfold pqdownheap. rewrite bt_heap_get. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  destruct (pqdownheap_loop 32 _ t (arr_get HP k) k (k * 2)); reflexivity.
Qed.

Notation Wpq L := [(dl_As L + 3008, dl_As L + 5300)] (only parsing).

Definition apqR (L : dlay) (T v k j : Z) (x10 x14 x15 x20 x22 x23 x24 x25 x26 : word) (ra sp gp tp x27 : word) :=
  mkR ra sp gp tp (wz SHB) (wz v) (wz k) (wz (ONES - (dl_As L + 5308))) (wz 1) x10 (wz T) (wz (T + v * 4)) (wz (dl_As L + 5308 + v))
      x14 x15 (wz (dl_As L + 3008)) (wz (ONES - (dl_As L + 3008))) (wz (Z.shiftr (T + v * 4) 3 + SHB)) (wz 1) x20 (wz j) x22 x23 x24 x25 x26 x27
      (wz (Z.shiftr (dl_As L + 5300) 3 + SHB)) (wz 1) (wz 572) (wz (dl_As L + 5308)).

Section PQ.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma apq_sel : forall (T N k j q HL v : Z) (FC DL HP DP : arr) (m0 : mem)
    (x14 x15 x20 x23 x24 x25 x26 ra sp gp tp x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u32arr bosegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bosegs m (dl_As L + 5308) (av8 DP 573) ->
  ct_readable [] m T FC DL N -> mem_inv bosegs m ->
  munch (Wpq L) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wpq L) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  j = 2 * q -> 1 <= j <= HL -> HL < 573 -> 0 <= v < N ->
  evt bosegs (fun ms' => exists x14' x22' x23' x24' x25' x26',
               ms' = MS (apqR L T v k j (wz (dl_As L + 5300)) x14' (wz (sel3 FC HL DP HP j)) x20 x22' x23' x24' x25' x26' ra sp gp tp x27) F (wz PQ_CMP) fc None m (seg_rom bosegs))
      (MS (apqR L T v k j (wz (dl_As L + 5300)) x14 x15 x20 (wz HL) x23 x24 x25 x26 ra sp gp tp x27) F (wz PQ_HEAD) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros HPA DPA RDT MI MU WM AM AL4 RT1 RT2 RN PQ RFC RDP Ej Rj RHL Rv. unfold apqR, PQ_HEAD, PQ_CMP.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  zs2. zstep. br_cases K.
  -
    zstep. apply evt_done. unfold sel3, smal. decide_bools. exn_6. reflexivity.
  - pose proof (PQ j ltac:(lia)) as Rhj. pose proof (PQ (j + 1) ltac:(lia)) as Rhj1.
    pose proof (u32arr_read bosegs m _ (av32 HP 573) j _ (wa (dl_As L + 3008 + j * 4)) HPA (av32_nth HP 573 j ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDj.
    pose proof (u32arr_read bosegs m _ (av32 HP 573) (j + 1) _ (wa (dl_As L + 3008 + (j + 1) * 4)) HPA (av32_nth HP 573 (j + 1) ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDj1.
    destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI (arr_get HP j) ltac:(lia)) as [RDfj _].
    destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI (arr_get HP (j + 1)) ltac:(lia)) as [RDfj1 _].
    replace (T + 4 * arr_get HP j) with (T + arr_get HP j * 4) in RDfj by lia. replace (T + 4 * arr_get HP (j + 1)) with (T + arr_get HP (j + 1) * 4) in RDfj1 by lia.
    pose proof (RFC _ Rhj) as Rfj. pose proof (RFC _ Rhj1) as Rfj1.

    zstep. gF. zstep. shl_norm. ustep PQ_TRAP. zstep.
    ck3. sl. zs2.
    zstep. shl_norm. zstep.
    zstep. ustep PQ_TRAP.
    zstep. zstep. zstep. zstep. ustep PQ_TRAP.
    ustep PQ_TRAP.
    zstep. ustep PQ_TRAP.
    ck3. sl.

    zstep. shl_norm. zstep.
    ck3. zs. rewrite (zx16_small (arr_get FC (arr_get HP (j + 1)))) by lia. sl.
    zs2.
    zstep. shl_norm. zstep.
    ustep PQ_TRAP. zstep. zstep. zstep. zstep. ustep PQ_TRAP. zstep. ustep PQ_TRAP.
    ck3. sl.
    zs. rewrite (zx16_small (arr_get FC (arr_get HP j))) by lia.
    zstep. br_cases K1.
    +
      zstep. br_cases_s K2.
      *
        zstep. apply evt_done. unfold sel3, smal. decide_bools. exn_6. reflexivity.
      *
        pose proof (u8arr_read bosegs m _ (av8 DP 573) (arr_get HP j) _ (wa (dl_As L + 5308 + arr_get HP j)) DPA (av8_nth DP 573 (arr_get HP j) ltac:(lia)) ltac:(lia) eq_refl) as RDdj.
        pose proof (u8arr_read bosegs m _ (av8 DP 573) (arr_get HP (j + 1)) _ (wa (dl_As L + 5308 + arr_get HP (j + 1))) DPA (av8_nth DP 573 (arr_get HP (j + 1)) ltac:(lia)) ltac:(lia) eq_refl) as RDdj1.
        pose proof (RDP (arr_get HP j) ltac:(lia)) as Rdj. pose proof (RDP (arr_get HP (j + 1)) ltac:(lia)) as Rdj1.
        gF. ustep PQ_TRAP. zstep. ck3. sl.
        gF. ustep PQ_TRAP. zstep. ck3.
        zsb. rewrite (bv8_small (arr_get DP (arr_get HP (j + 1)))) by lia.
        sl.
        zsb. rewrite (bv8_small (arr_get DP (arr_get HP j))) by lia.
        zstep.
        zstep. br_cases K3.
        -- zstep. zstep. apply evt_done. unfold sel3, smal. decide_bools. exn_6. reflexivity.
        -- zstep. apply evt_done. unfold sel3, smal. decide_bools. exn_6. reflexivity.
    +
      zstep. zstep. apply evt_done. unfold sel3, smal. decide_bools. exn_6. reflexivity.
Qed.

Lemma apq_cmp : forall (T N k jj j0 HL v : Z) (FC DL HP DP : arr) (m0 : mem)
    (x14 x20 x22 x23 x24 x25 x26 ra sp gp tp x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u32arr bosegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bosegs m (dl_As L + 5308) (av8 DP 573) ->
  ct_readable [] m T FC DL N -> mem_inv bosegs m ->
  munch (Wpq L) m0 m -> wmono bosegs m0 m -> (forall m', munch (Wpq L) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  1 <= jj <= HL -> HL < 573 -> 0 <= v < N -> 1 <= k < 573 ->
  evt bosegs (fun ms' => exists x10v x14' x15v x22' x23' x24' x25' x26' pcx,
               ms' = MS (apqR L T v k (arr_get HP jj) (wz x10v) x14' (wz x15v) x20 x22' x23' x24' x25' x26' ra sp gp tp x27) F (wz pcx) fc None m (seg_rom bosegs)
               /\ ((pcx = PQ_FIN2 /\ x10v = k * 4 /\ smal FC DP v (arr_get HP jj) = true)
                   \/ (pcx = PQ_CONT /\ x10v = dl_As L + 5300 /\ x15v = jj /\ smal FC DP v (arr_get HP jj) = false)))
      (MS (apqR L T v k j0 (wz (dl_As L + 5300)) x14 (wz jj) x20 x22 x23 x24 x25 x26 ra sp gp tp x27) F (wz PQ_CMP) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros HPA DPA RDT MI MU WM AM AL4 RT1 RT2 RN PQ RFC RDP Rj RHL Rv Rk. unfold apqR, PQ_CMP.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  pose proof (PQ jj Rj) as Rhj.
  pose proof (u32arr_read bosegs m _ (av32 HP 573) jj _ (wa (dl_As L + 3008 + jj * 4)) HPA (av32_nth HP 573 jj ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDj.
  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI (arr_get HP jj) ltac:(lia)) as [RDfj _].
  destruct (RDT m (munch_refl _ _) (wmono_refl _ _) MI v ltac:(lia)) as [RDfv _].
  replace (T + 4 * arr_get HP jj) with (T + arr_get HP jj * 4) in RDfj by lia. replace (T + 4 * v) with (T + v * 4) in RDfv by lia.
  pose proof (RFC _ Rhj) as Rfj. pose proof (RFC _ Rv) as Rfv.

  ustep PQ_TRAP. ustep PQ_TRAP.
  zstep. sl.
  gF. zstep. shl_norm. ustep PQ_TRAP. zstep.
  ck3. zs. rewrite (zx16_small (arr_get FC v)) by lia. sl.
  zs2.
  zstep. shl_norm. zstep.
  ustep PQ_TRAP. zstep. zstep. zstep. zstep. ustep PQ_TRAP. zstep. ustep PQ_TRAP.
  ck3. sl.
  zs. rewrite (zx16_small (arr_get FC (arr_get HP jj))) by lia.
  zstep. br_cases K1.
  -
    zstep. zstep. shl_norm. ustep PQ_TRAP.
    apply evt_done. exn_9. split; [reflexivity|]. left. split; [reflexivity|]. split; [reflexivity|]. unfold smal. decide_bools. reflexivity.
  - zstep. br_cases_s K2.
    +
      apply evt_done. exn_9. split; [reflexivity|]. right. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. unfold smal. decide_bools. reflexivity.
    + pose proof (u8arr_read bosegs m _ (av8 DP 573) (arr_get HP jj) _ (wa (dl_As L + 5308 + arr_get HP jj)) DPA (av8_nth DP 573 (arr_get HP jj) ltac:(lia)) ltac:(lia) eq_refl) as RDdj.
      pose proof (u8arr_read bosegs m _ (av8 DP 573) v _ (wa (dl_As L + 5308 + v)) DPA (av8_nth DP 573 v ltac:(lia)) ltac:(lia) eq_refl) as RDdv.
      pose proof (RDP (arr_get HP jj) ltac:(lia)) as Rdj. pose proof (RDP v ltac:(lia)) as Rdv.
      gF. ustep PQ_TRAP. ck3. sl.
      gF. ustep PQ_TRAP. zstep.
      ck3.
      zsb. rewrite (bv8_small (arr_get DP v)) by lia.
      sl.
      zsb. rewrite (bv8_small (arr_get DP (arr_get HP jj))) by lia.
      zstep. br_cases K3.
      *
        zstep. shl_norm. gTi.
        apply evt_done. exn_9. split; [reflexivity|]. left. split; [reflexivity|]. split; [reflexivity|]. unfold smal. decide_bools. reflexivity.
      * apply evt_done. exn_9. split; [reflexivity|]. right. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. unfold smal. decide_bools. reflexivity.
Qed.

Definition apq_loop_post (L : dlay) (s : deflate_state) (t : tree_id) (T N HL HM v : Z) (FC DL DP BC : arr) (OL SL MC : Z) (R : deflate_state * Z)
    (x20 ra sp gp tp x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x14 x15 x22 x23 x24 x25 x26 jv HP' k' m',
    ms' = MS (apqR L T v k' jv (wz (k' * 4)) x14 x15 x20 x22 x23 x24 x25 x26 ra sp gp tp x27) F (wz PQ_FIN2) fc None m' (seg_rom bosegs)
    /\ munch (Wpq L) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ u32arr bosegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr bosegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells bosegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)]
    /\ R = (bt_upd s t FC DL HP' HL HM DP BC OL SL MC, k')
    /\ arr_len HP' = 573 /\ (forall i, 1 <= i <= HL -> 0 <= arr_get HP' i < N) /\ 1 <= k' <= HL.

Lemma apq_loop : forall (f : nat) (s : deflate_state) (t : tree_id) (T N HL HM v : Z) (FC DL DP BC : arr) (OL SL MC : Z) (R : deflate_state * Z) (m0 : mem)
    (HP : arr) (k j q : Z)
    (x14 x15 x20 x23 x24 x25 x26 ra sp gp tp x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u32arr bosegs m (dl_As L + 3008) (av32 HP 573) -> u8arr bosegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells bosegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  ct_readable (Wpq L) m0 T FC DL N -> mem_inv bosegs m -> munch (Wpq L) m0 m -> wmono bosegs m0 m ->
  (forall m', munch (Wpq L) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> arr_len HP = 573 ->
  (forall i, 1 <= i <= HL -> 0 <= arr_get HP i < N) -> (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  j = 2 * q -> 1 <= k -> k < j -> j <= HL -> HL < 573 -> 0 <= v < N -> fuel_ok f j HL ->
  R = pqdownheap_loop f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t v k j ->
  evt bosegs (apq_loop_post L s t T N HL HM v FC DL DP BC OL SL MC R x20 ra sp gp tp x27 F fc m0)
      (MS (apqR L T v k j (wz (dl_As L + 5300)) x14 x15 x20 (wz HL) x23 x24 x25 x26 ra sp gp tp x27) F (wz PQ_HEAD) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  induction f as [|f IH]; intros until m; intros HPA DPA GC RDT MI MU WM AM AL4 RT1 RT2 RN LHP PQ RFC RDP Ej Rk Rkj Rj RHL Rv FU ER.
  - apply fuel_ok_0 in FU. lia.
  - assert (RDTm : ct_readable [] m T FC DL N) by (eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| intros xx Hxx; cbn [outside] in *; tauto]).
    pose proof (RefBuildTree3.sel3_range FC HL DP HP j ltac:(lia)) as Rs3.
    rewrite RefBuildTree3.loop3_S_sel in ER by lia.
    eapply evt_cut; [eapply (apq_sel T N k j q HL v FC DL HP DP m0); try eassumption; lia|]. intros ms' (x14' & x22' & x23' & x24' & x25' & x26' & ->).
    eapply evt_cut; [eapply (apq_cmp T N k (sel3 FC HL DP HP j) j HL v FC DL HP DP m0); try eassumption; lia|].
    intros ms' (x10v & x14'' & x15v & x22'' & x23'' & x24'' & x25'' & x26'' & pcx & -> & [(-> & -> & SM)|(-> & -> & -> & SM)]); rewrite SM in ER.
    +
      apply evt_done. unfold apq_loop_post. exn_11.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HPA|]. split; [exact DPA|]. split; [exact GC|].
      split; [exact ER|]. split; [exact LHP|]. split; [exact PQ| lia].
    +
      set (j' := sel3 FC HL DP HP j) in *.
      pose proof (PQ j' ltac:(lia)) as Rhj.
      pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
      pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
      unfold apqR, PQ_CONT.
      zstep. shl_norm. ustep PQ_TRAP. zstep.
      ck3. sl.
      h32_store HPA HP 573 (dl_As L + 3008) k (arr_get HP j') ltac:(reflexivity).
      zstep. sl.
      zs2.
      zstep. shl_norm. zs2. zstep. try reg_as (j' + 0) j'.
      zstep. br_cases K.
      *
        eapply (IH s t T N HL HM v FC DL DP BC OL SL MC R m0 (arr_set HP k (arr_get HP j')) j' (j' * 2) j');
          [exact HPA| exact DPA| exact GC| exact RDT| eassumption| exact MU| exact WM| exact AM| exact AL4| exact RT1| exact RT2| exact RN| rewrite arr_len_set; exact LHP
          | | exact RFC| exact RDP| lia| lia| lia| lia| exact RHL| exact Rv| eapply fuel_ok_S; [exact FU| lia| lia]| exact ER].
        intros i Hi. destruct (Z.eq_dec k i) as [<-|NE]; [rewrite arr_get_set_same by lia; exact Rhj| rewrite arr_get_set_other by exact NE; apply PQ; exact Hi].
      *
        rewrite pq_out in ER by (rewrite bt_heap_len; lia).
        zstep. zstep. shl_norm. ustep PQ_TRAP.
        apply evt_done. unfold apq_loop_post, apqR. exn_11.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact HPA|]. split; [exact DPA|]. split; [exact GC|].
        split; [exact ER|]. split; [rewrite arr_len_set; exact LHP|]. split; [|lia].
        intros i Hi. destruct (Z.eq_dec k i) as [<-|NE]; [rewrite arr_get_set_same by lia; exact Rhj| rewrite arr_get_set_other by exact NE; apply PQ; exact Hi].
Qed.
End PQ.
