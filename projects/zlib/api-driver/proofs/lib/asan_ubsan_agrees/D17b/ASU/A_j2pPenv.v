From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_j2pPenv () := KReplay.lz_vm "##,-K47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C46Stdlib5Lists4List7forallb!tD=prod00!sF,7Numbers7BinNums1Z!sD/!sd3list00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3ASU9A_j2pPenv7str_okfC!tB+!uE%7ListDef6firstn!vE<3nat02!sEA1C;!u#_4DUAU3Tr25PenvA<A_SPINE_STRS!u,;5skipn".
Local Notation zb := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pExit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition upz (lo hi : Z) : bool :=
  forallb (fun k => let G := lo / 8 + Z.of_nat k in
                    match lit_find asan_mem_facts (2147450880 + G) with
                    | Some z => (z =? 0) || ((Z.min (8 * G + 8) hi - 8 * G <=? z) && (z <=? 7))
                    | None => false
                    end)
          (seq 0 (Z.to_nat ((hi - 1) / 8 - lo / 8 + 1))).

Definition rlo64 (a : Z) : Z := a / 64 * 64.
Definition rhi64 (a n : Z) : Z := (a + n + 63) / 64 * 64.
Definition winz (a n : Z) : bool :=
  wbytes_ok (shadow_of (rlo64 a)) (Z.of_nat (nshz (rlo64 a) (rhi64 a n - rlo64 a))).

Definition str_ok (p : Z * list Z) : bool :=
  let a := fst p in let s := snd p in
  rbytes_ok a (zb s ++ [Z_to_bv 8 0]) && forallb (fun c => (0 <? c) && (c <? 256)) s
  && (65536 <=? a) && (a + zlength s + 8 <=? AddrAU.f__start) && (a + zlength s + 1 + 8 <=? SHB) && (zlength s + 1 <=? 2 ^ 40)
  && upz a (a + zlength s + 1) && winz a (zlength s + 1).

(** the same check with the fact list filtered to the string's range first, so each byte's lookups scan only the facts near
    it (any sub-list of the facts is sound) *)
Definition fnear (lo hi : Z) (f : mfact) : bool :=
  match f with
  | MImg lo' hi' => (lo' <? hi) && (lo <? hi')
  | MZero (ZLit b) n => (b <? hi) && (lo <? b + n)
  | MZeroC (ZLit b) n => (b <? hi) && (lo <? b + n)
  | MFill (ZLit b) n _ => (b <? hi) && (lo <? b + n)
  | MCell (ZLit b) w (ZLit _) => (b <? hi) && (lo <? b + Z.of_nat w)
  | _ => false
  end.
Definition rbyte_in (fs : list mfact) (a : Z) : option Z :=
  match lit_find fs a with
  | Some z => Some z
  | None => if existsb (mimg_covers a (a + 1)) fs
            then option_map bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom asegs (wa a)) else None
  end.
Definition rbytes_in (fs : list mfact) (A : Z) (bs : list byte) : bool :=
  forallb (fun i => match rbyte_in fs (A + Z.of_nat i) with
                    | Some z => Z.eqb z (bv_unsigned (nth i bs (Z_to_bv 8 0)))
                    | None => false end)
          (seq 0 (length bs)).
Definition str_okf (p : Z * list Z) : bool :=
  let a := fst p in let s := snd p in
  rbytes_in (List.filter (fnear a (a + zlength s + 1)) asan_mem_facts) a (zb s ++ [Z_to_bv 8 0])
  && forallb (fun c => (0 <? c) && (c <? 256)) s
  && (65536 <=? a) && (a + zlength s + 8 <=? AddrAU.f__start) && (a + zlength s + 1 + 8 <=? SHB) && (zlength s + 1 <=? 2 ^ 40)
  && upz a (a + zlength s + 1) && winz a (zlength s + 1).

(** the spine's strings in two closed checks (each its own Qed) *)
Lemma penv_strs1 : forallb str_okf (firstn 45 PenvA.A_SPINE_STRS) = true.
Proof. ltac2:(KReplay.run1z (kr_t_A_j2pPenv ()) [] "##&jp%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg002@g002`S12g003>Q12O1O2S13g003^g0052Q!s3$5QS14Q!s%~!s%Kg0060O1!s${g006OO3O3Q11O3do").
Qed.
Lemma penv_strs2 : forallb str_okf (skipn 45 PenvA.A_SPINE_STRS) = true.
Proof. ltac2:(KReplay.run1z (kr_t_A_j2pPenv ()) [] "##&jp%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg002@g002`S12g003>Q12O1O2S13g003^g007iQ!s3$5QS14Q!s%~!s%Kg0060O1!s${g006OO3O3Q11O3do").
Qed.

Section JPENV.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).
  Ltac ja := jauto en inp w V m mo J.

  Lemma upz_sound : forall lo hi, upz lo hi = true -> 0 <= lo -> lo < hi -> hi <= 2 ^ 47 -> Shadow.unpoisoned m lo hi.
  Proof using J.
    intros lo hi H H0 H1 H2. unfold Shadow.unpoisoned. split; [lia|]. split; [change (2 ^ 47) with 140737488355328 in H2; lia|].
    intros G _ HG1 HG2.
    assert (GL : lo / 8 <= G) by (Z.div_mod_to_equations; lia).
    assert (GH : G <= (hi - 1) / 8) by (Z.div_mod_to_equations; lia).
    unfold upz in H. rewrite forallb_forall in H.
    specialize (H (Z.to_nat (G - lo / 8)) ltac:(apply in_seq; lia)). cbv beta zeta in H.
    replace (lo / 8 + Z.of_nat (Z.to_nat (G - lo / 8))) with G in H by lia.
    destruct (lit_find asan_mem_facts (2147450880 + G)) as [z|] eqn:E; [|discriminate].
    pose proof (lit_find_sound asegs V m _ _ z (j_mfc en inp w V m mo J) E) as [R _].
    assert (G0 : 0 <= G) by (Z.div_mod_to_equations; lia).
    assert (G1 : G < 2 ^ 44) by (change (2 ^ 47) with 140737488355328 in H2; change (2 ^ 44) with 17592186044416;
                                 Z.div_mod_to_equations; lia).
    rewrite AImg.ref_mrd_overlay in R
      by (rewrite wa_unsigned by (change (2 ^ 44) with 17592186044416 in G1; change (2 ^ 64) with 18446744073709551616; lia);
          lia).
    exists (Z_to_bv 8 z). split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF; exact R|].
    assert (Z07 : 0 <= z <= 7 /\ ((z = 0) \/ (Z.min (8 * G + 8) hi - 8 * G <= z <= 7))).
    { apply orb_prop in H. destruct H as [H|H].
      - apply Z.eqb_eq in H. subst z. split; [lia | left; reflexivity].
      - apply andb_prop in H as [Ha Hb]. apply Z.leb_le in Ha, Hb. split; [lia | right; lia]. }
    destruct Z07 as (Z07 & ZC).
    assert (SV : Shadow.sval (Z_to_bv 8 z) = z).
    { unfold Shadow.sval.
      assert (Ez : z = 0 \/ z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5 \/ z = 6 \/ z = 7) by lia.
      destruct Ez as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; reflexivity. }
    unfold Shadow.gran_ok. rewrite SV. destruct ZC as [ZC|ZC]; [left; exact ZC | right; exact ZC].
  Qed.

  Lemma winz_sound : forall a n, winz a n = true -> 0 <= a -> 0 <= n -> a + n + 8 <= SHB -> n <= 2 ^ 40 ->
    Callee6a.asan_win m a n.
  Proof using J.
    intros a n H H0 H1 H2 H3. unfold Callee6a.asan_win.
    split; [unfold amem_rng; left; lia|]. split; [exact H3|].
    exists (rlo64 a), (rhi64 a n). unfold rlo64, rhi64.
    split; [apply Z.mod_mul; lia|]. split; [apply Z.mod_mul; lia|].
    split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    unfold shw. unfold winz, rlo64, rhi64 in H.
    unfold SHB in H2.
    apply (j_wbytes en inp w V m mo J); [exact H| | |].
    - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - lia.
    - unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). change (2 ^ 64) with 18446744073709551616.
      Z.div_mod_to_equations. lia.
  Qed.

  Lemma str_ok_sound : forall a s, str_ok (a, s) = true -> PenvA.astr_memA m a s.
  Proof using J.
    intros a s H. unfold str_ok in H. cbn [fst snd] in H.
    apply andb_prop in H as [H HW]. apply andb_prop in H as [H HU]. apply andb_prop in H as [H H40].
    apply andb_prop in H as [H HS]. apply andb_prop in H as [H HT]. apply andb_prop in H as [H HA].
    apply andb_prop in H as [HB HC].
    apply Z.leb_le in HA, HT, HS, H40.
    assert (ZL : 0 <= zlength s) by (unfold zlength; lia).
    unfold PenvA.astr_memA. split.
    { apply (j_rbytes en inp w V m mo J); [exact HB | lia |].
      rewrite length_app. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb. rewrite length_map. cbn [length]. unfold zlength in HT.
      change (2 ^ 64) with 18446744073709551616. lia. }
    split.
    { rewrite forallb_forall in HC. apply Forall_forall. intros c Hc. specialize (HC c Hc).
      apply andb_prop in HC as [C1 C2]. apply Z.ltb_lt in C1, C2. lia. }
    split; [lia|]. split; [lia|]. split.
    - apply upz_sound; [exact HU | lia | lia | unfold SHB in HS; change (2 ^ 47) with 140737488355328; lia].
    - apply winz_sound; [exact HW | lia | lia | lia | exact H40].
  Qed.

  Lemma mf_filter : forall p, Forall (mfact_ok asegs V m) (List.filter p asan_mem_facts).
  Proof using J.
    intros p. apply Forall_forall. intros f Hf. apply filter_In in Hf as [Hf _].
    exact (proj1 (Forall_forall _ _) (j_mfc en inp w V m mo J) f Hf).
  Qed.

  Lemma rbyte_in_sound : forall fs a z, Forall (mfact_ok asegs V m) fs -> 0 <= a < 2 ^ 64 -> rbyte_in fs a = Some z ->
    mrd asegs m (wa a) = Some (Z_to_bv 8 z).
  Proof using.
    intros fs a z HF Ha H. unfold rbyte_in in H. destruct (lit_find fs a) as [z'|] eqn:E.
    - injection H as <-. exact (proj1 (lit_find_sound asegs V m fs a z' HF E)).
    - destruct (existsb (mimg_covers a (a + 1)) fs) eqn:C; [|discriminate].
      assert (HN : m (wa a) = None) by exact (mimg_cover asegs V m fs a (a + 1) HF C a ltac:(lia)).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom asegs (wa a)) as [b|] eqn:R; [|discriminate].
      cbn in H. injection H as <-.
      unfold mrd. rewrite HN, R. f_equal. apply bv_eq. rewrite Z_to_bv_unsigned. symmetry. apply bv_wrap_small.
      apply bv_unsigned_in_range.
  Qed.

  Lemma j_rbytes_in : forall fs A bs, Forall (mfact_ok asegs V m) fs -> rbytes_in fs A bs = true -> 0 <= A ->
    A + Z.of_nat (length bs) <= 2 ^ 64 -> bytes_at asegs m A bs.
  Proof using.
    intros fs A bs HF HB H0 H1. split; [lia|]. split; [lia|]. intros i Hi.
    unfold rbytes_in in HB. rewrite forallb_forall in HB. specialize (HB i ltac:(apply in_seq; lia)).
    destruct (rbyte_in fs (A + Z.of_nat i)) as [z|] eqn:E; [|discriminate]. apply Z.eqb_eq in HB.
    rewrite (rbyte_in_sound fs (A + Z.of_nat i) z HF ltac:(lia) E). rewrite (nth_error_nth' bs (Z_to_bv 8 0) Hi).
    f_equal. apply bv_eq. rewrite Z_to_bv_unsigned, HB. apply bv_wrap_small. apply bv_unsigned_in_range.
  Qed.

  Lemma str_okf_sound : forall a s, str_okf (a, s) = true -> PenvA.astr_memA m a s.
  Proof using J.
    intros a s H. unfold str_okf in H. cbn [fst snd] in H.
    apply andb_prop in H as [H HW]. apply andb_prop in H as [H HU]. apply andb_prop in H as [H H40].
    apply andb_prop in H as [H HS]. apply andb_prop in H as [H HT]. apply andb_prop in H as [H HA].
    apply andb_prop in H as [HB HC].
    apply Z.leb_le in HA, HT, HS, H40.
    assert (ZL : 0 <= zlength s) by (unfold zlength; lia).
    unfold PenvA.astr_memA. split.
    { apply (j_rbytes_in (List.filter (fnear a (a + zlength s + 1)) asan_mem_facts) a _ (mf_filter _)); [exact HB | lia |].
      rewrite length_app. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb. rewrite length_map. cbn [length]. unfold zlength in HT.
      change (2 ^ 64) with 18446744073709551616. lia. }
    split.
    { rewrite forallb_forall in HC. apply Forall_forall. intros c Hc. specialize (HC c Hc).
      apply andb_prop in HC as [C1 C2]. apply Z.ltb_lt in C1, C2. lia. }
    split; [lia|]. split; [lia|]. split.
    - apply upz_sound; [exact HU | lia | lia | unfold SHB in HS; change (2 ^ 47) with 140737488355328; lia].
    - apply winz_sound; [exact HW | lia | lia | lia | exact H40].
  Qed.

  Lemma j_ashenv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv m.
  Proof using J. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv. jconj; ja. Qed.

  Lemma j_rclean : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.rclean m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout.
  Proof using J.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.rclean, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_hi
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rhi].
    split; [|lia]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.shclean.
    split; [apply upz_sound; [vm_compute; reflexivity | lia | lia | change (2 ^ 47) with 140737488355328; lia]|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.hull64; jconj; vm_compute;
            first [discriminate | reflexivity]|].
    split; [apply (j_wbytes en inp w V m mo J);
            [vm_compute; reflexivity | vm_compute; discriminate | vm_compute; discriminate | vm_compute; discriminate]|].
    unfold Shadow.app_blk. split; [vm_compute; discriminate|]. left. jconj; vm_compute; discriminate.
  Qed.

  Lemma j_penv : PenvA.penvA_m m.
  Proof using J.
    unfold PenvA.penvA_m. split; [exact j_ashenv|]. split.
    { exists (Z_to_bv 64 (V 45%nat)). split; [ja | exact (j_guard en inp w V m mo J)]. }
    split; [exact j_rclean|].
    assert (HF : forallb str_okf PenvA.A_SPINE_STRS = true).
    { rewrite <- (firstn_skipn 45 PenvA.A_SPINE_STRS), forallb_app, penv_strs1, penv_strs2. reflexivity. }
    rewrite forallb_forall in HF. apply Forall_forall. intros [a s] Hin. apply str_okf_sound. exact (HF _ Hin).
  Qed.
End JPENV.
