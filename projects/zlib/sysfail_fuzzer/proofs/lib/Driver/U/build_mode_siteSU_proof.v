(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import build_mode_siteSU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition HIDE (P : Prop) : Prop := P.
Ltac dj_hide := repeat match goal with H : (?a <= ?b \/ ?c <= ?d) |- _ => change (HIDE (a <= b \/ c <= d)) in H end.
Ltac dj_show := unfold HIDE in *.
 
Definition BOX (P : Prop) : Prop := P.

 
Lemma mod5_rcp : forall b, 0 <= b < 256 ->
  ((Z.land b 255 - (Z.land b 255 * 3689348814741910324) ≫ 64 mod 18446744073709551616) mod 18446744073709551616)
  - (((Z.land b 255 * 3689348814741910324) ≫ 64 mod 18446744073709551616) ≪ 2 mod 18446744073709551616) = b mod 5.
Proof.
  intros b Hb.
  pose proof (byte_cases (fun x => Z.eqb (((Z.land x 255 - (Z.land x 255 * 3689348814741910324) ≫ 64 mod 18446744073709551616) mod 18446744073709551616)
    - (((Z.land x 255 * 3689348814741910324) ≫ 64 mod 18446744073709551616) ≪ 2 mod 18446744073709551616)) (x mod 5))
    ltac:(vm_compute; reflexivity) b Hb) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
 
Lemma q7_rcp : forall x, 0 <= x < 256 -> (Z.land x 255 * 2635249153387078803) ≫ 64 = x / 7.
Proof.
  intros x Hx.
  pose proof (byte_cases (fun y => Z.eqb ((Z.land y 255 * 2635249153387078803) ≫ 64) (y / 7)) ltac:(vm_compute; reflexivity) x Hx) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma mod7_rcp : forall x, 0 <= x < 256 ->
  (Z.land x 255 + x / 7) mod 18446744073709551616 - ((x / 7) ≪ 3 mod 18446744073709551616) = x mod 7.
Proof.
  intros x Hx.
  pose proof (byte_cases (fun y => Z.eqb ((Z.land y 255 + y / 7) mod 18446744073709551616 - ((y / 7) ≪ 3 mod 18446744073709551616)) (y mod 7))
    ltac:(vm_compute; reflexivity) x Hx) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

 
Lemma base_ro : ro_bytes psegsUS AddrUS.d_build_mode__base (map (Z_to_bv 8) ZArmsD.GZ_BASE).
Proof. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.
Lemma extra_ro : ro_bytes psegsUS AddrUS.d_build_mode__extra (map (Z_to_bv 8) ZArmsD.GZ_EXTRA).
Proof. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.
Lemma base_nth : forall j, 0 <= j < 5 ->
  nth_error (map (Z_to_bv 8) ZArmsD.GZ_BASE) (Z.to_nat j) = Some (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE j)).
Proof.
  intros j Hj. assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4) as C by lia.
  destruct C as [->|[->|[->|[->| ->]]]]; vm_compute; reflexivity.
Qed.
Lemma base_range : forall j, 0 <= j < 5 -> 0 <= Prelim.znth ZArmsD.GZ_BASE j < 256.
Proof.
  intros j Hj. assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4) as C by lia.
  destruct C as [->|[->|[->|[->| ->]]]]; vm_compute; split; congruence.
Qed.

 
Lemma le1_byte : forall x, 0 <= x < 256 -> le1 (Z_to_bv 64 (bv_unsigned (Z_to_bv 8 x))) = [Z_to_bv 8 x].
Proof.
  intros x Hx. rewrite (unsigned_lit8 x Hx). unfold le1. cbn [Z_to_le_bytes].
  rewrite unsigned_lit by lia. f_equal;
  try (apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 8) with 256; rewrite Z.mod_mod by lia; reflexivity).
Qed.

 
Lemma nth_mode : forall (s : list Z) (rest : list byte) i, 0 <= i <= Z.of_nat (length s) ->
  nth_error (map (Z_to_bv 8) (s ++ [0]) ++ rest) (Z.to_nat i) = Some (Z_to_bv 8 (nth (Z.to_nat i) (s ++ [0]) 0)).
Proof.
  intros s rest i Hi. rewrite nth_error_app1 by (rewrite length_map, length_app; cbn; lia).
  rewrite nth_error_map. rewrite (nth_error_nth' (s ++ [0]) 0) by (rewrite length_app; cbn; lia). reflexivity.
Qed.
Lemma nth_mode_last : forall (s : list Z), nth (length s) (s ++ [0]) 0 = 0.
Proof. intros s. rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.
Lemma nth_mode_in : forall (s : list Z) k, (k < length s)%nat -> nth k (s ++ [0]) 0 = nth k s 0.
Proof. intros s k Hk. apply app_nth1. exact Hk. Qed.
 
Lemma gz_rw_snoc : forall (l : list Z) ch, ZArmsD.gz_rw (l ++ [ch]) =
  (if ch =? 114 then 1 else if (ch =? 119) || (ch =? 97) then 2 else ZArmsD.gz_rw l).
Proof. intros l ch. unfold ZArmsD.gz_rw. rewrite fold_left_app. reflexivity. Qed.
Lemma firstn_snoc : forall (s : list Z) k, (k < length s)%nat -> firstn (S k) s = firstn k s ++ [nth k s 0].
Proof.
  induction s as [|x s IH]; intros k Hk; cbn in Hk; [lia|]. destruct k as [|k]; [reflexivity|].
  cbn [firstn nth]. rewrite (IH k) by lia. reflexivity.
Qed.
Lemma land3_mod4 : forall a, 0 <= a -> a mod 4 = 0 -> Z.land a 3 = 0.
Proof. intros a Ha H. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. exact H. Qed.
 
Lemma mod21_rcp : forall x, 0 <= x < 256 ->
  Z.land (bv_swrap 32 (x - ((((((bv_swrap 32 (x - ((Z.land x 255 * 135) mod 18446744073709551616) ≫ 8) mod 18446744073709551616) ≪ 56 mod 18446744073709551616) ≫ 57 + ((Z.land x 255 * 135) mod 18446744073709551616) ≫ 8) mod 18446744073709551616) ≪ 56 mod 18446744073709551616) ≫ 60 * 21) mod 18446744073709551616) mod 18446744073709551616) 255
  = x mod 21.
Proof.
  intros x Hx.
  pose proof (byte_cases (fun y => Z.eqb (Z.land (bv_swrap 32 (y - ((((((bv_swrap 32 (y - ((Z.land y 255 * 135) mod 18446744073709551616) ≫ 8) mod 18446744073709551616) ≪ 56 mod 18446744073709551616) ≫ 57 + ((Z.land y 255 * 135) mod 18446744073709551616) ≫ 8) mod 18446744073709551616) ≪ 56 mod 18446744073709551616) ≫ 60 * 21) mod 18446744073709551616) mod 18446744073709551616) 255) (y mod 21))
    ltac:(vm_compute; reflexivity) x Hx) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma extra_nth : forall j, 0 <= j < 21 ->
  nth_error (map (Z_to_bv 8) ZArmsD.GZ_EXTRA) (Z.to_nat j) = Some (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_EXTRA j)).
Proof.
  intros j Hj. rewrite <- (Z2Nat.id j) at 2 by lia. remember (Z.to_nat j) as k eqn:Ek.
  assert (Hk : (k < 21)%nat) by lia. clear Ek Hj j.
  do 21 (destruct k as [|k]; [vm_compute; reflexivity|]). lia.
Qed.
Lemma extra_range : forall j, 0 <= j < 21 -> 0 < Prelim.znth ZArmsD.GZ_EXTRA j < 256.
Proof.
  intros j Hj. rewrite <- (Z2Nat.id j) by lia. remember (Z.to_nat j) as k eqn:Ek.
  assert (Hk : (k < 21)%nat) by lia. clear Ek Hj j.
  do 21 (destruct k as [|k]; [vm_compute; split; congruence|]). lia.
Qed.
Lemma base_pos : forall j, 0 <= j < 5 -> j <> 3 -> 0 < Prelim.znth ZArmsD.GZ_BASE j < 256.
Proof.
  intros j Hj N3. assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 4) as C by lia.
  destruct C as [->|[->|[->| ->]]]; vm_compute; split; congruence.
Qed.
 
Lemma bm_extrasU_S : forall fe payload pc k, bm_extrasU fe payload pc (S k) =
  let '(c, pc1) := U_u32.obyte fe payload pc in
  let '(rest, pc2) := bm_extrasU fe payload pc1 k in (Prelim.znth ZArmsD.GZ_EXTRA (c mod 21) :: rest, pc2).
Proof. reflexivity. Qed.
 
Lemma bm_model : forall fe payload pc0 b pc1 nx pc2 ex pc3,
  U_u32.obyte fe payload pc0 = (b, pc1) -> U_u32.obyte fe payload pc1 = (nx, pc2) ->
  bm_extrasU fe payload pc2 (Z.to_nat (nx mod 7)) = (ex, pc3) ->
  build_mode_funU fe payload pc0 =
    ((if Prelim.znth ZArmsD.GZ_BASE (b mod 5) =? 0 then [] else [Prelim.znth ZArmsD.GZ_BASE (b mod 5)]) ++ ex,
     ZArmsD.gz_rw ((if Prelim.znth ZArmsD.GZ_BASE (b mod 5) =? 0 then [] else [Prelim.znth ZArmsD.GZ_BASE (b mod 5)]) ++ ex), pc3).
Proof.
  intros fe payload pc0 b pc1 nx pc2 ex pc3 H1 H2 H3. unfold build_mode_funU.
  rewrite H1. cbv beta iota zeta. rewrite H2. cbv beta iota zeta. rewrite H3. cbv beta iota zeta. reflexivity.
Qed.
 
Lemma upd_mid : forall {X} (l rest : list X) (r x : X), upd (l ++ r :: rest) (length l) x = l ++ x :: rest.
Proof. intros X l. induction l as [|y l IH]; intros rest r x; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
 
Lemma lts_small : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed.
  rewrite (unsigned_lit a) by lia. rewrite (unsigned_lit b) by lia.
  replace (a <? 2^63) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (b <? 2^63) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Section BM.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA pmode prw lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis RAL : prw mod 4 = 0.
  Hypothesis PM0 : 0 < pmode.
  Hypothesis PM8 : pmode + 8 <= 2^64.
  Hypothesis SMV : pmode + 8 <= vA \/ vA + 648 <= pmode.
  Hypothesis SRV : prw + 4 <= vA \/ vA + 648 <= prw.
  Hypothesis SMR : pmode + 8 <= prw \/ prw + 4 <= pmode.
  Hypothesis SMP : pmode + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= pmode.
  Hypothesis SRP : prw + 4 <= mv_prog v \/ mv_prog v + mv_prog_len v <= prw.
  Hypothesis SMF : pmode + 8 <= sp - 96 \/ sp <= pmode.
  Hypothesis SRF : prw + 4 <= sp - 96 \/ sp <= prw.
  Hypothesis LO : lo + 96 <= sp.
  Hypothesis SEPV : sp <= vA.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.

  Let Q := U_build_mode_SU_post x3 x4 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA pmode prw v
             payload lo m.
  Let FRC : list cell := [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].
  Let MW : list (Z * Z) := [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4); (sp - 96, sp)].

   
  Lemma bm_scan : forall (n : nat) (i : Z) (s : list Z) (pcF : Z) (rest : list byte) (mm : word -> option byte)
      (ra a5 a6 s4 s5 s6 s7 s8 s9 s10 : word),
    n = Z.to_nat (Z.of_nat (length s) - i) -> 0 <= i <= Z.of_nat (length s) -> a5 = Z_to_bv 64 (pmode + i) ->
    (length s <= 7)%nat ->
    Forall (fun c => 0 < c < 256) s ->
    build_mode_funU (mv_frame_end v) payload (mv_pc v) = (s, ZArmsD.gz_rw s, pcF) ->
    VAT psegsUS mm vA (set_pc v pcF) -> u8ro psegsUS mm (mv_prog v) payload -> mem_inv psegsUS mm ->
    stk psegsUS mm lo (sp + -96) -> rw_cells psegsUS mm (sp + -96) FRC ->
    u8arr psegsUS mm pmode (map (Z_to_bv 8) (s ++ [0]) ++ rest) -> length (map (Z_to_bv 8) (s ++ [0]) ++ rest) = 8%nat ->
    rw_cells psegsUS mm prw [C4 (Z_to_bv 64 (ZArmsD.gz_rw (firstn (Z.to_nat i) s)))] ->
    munch MW m mm -> wmono psegsUS m mm ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (sp + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 prw) (Z_to_bv 64 pmode) (Z_to_bv 64 (i + 1))
                         (Z_to_bv 64 113) (Z_to_bv 64 97) (Z_to_bv 64 114) (Z_to_bv 64 119) a5 a6 x17
                         (Z_to_bv 64 vA) (Z_to_bv 64 (18446744073709551615 - pmode)) s4 s5 s6 s7 s8 s9 s10 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_build_mode + 0x168))) fc None mm (seg_rom psegsUS)).
  Proof.
    induction n as [|n IH]; intros i s pcF rest mm ra a5 a6 s4 s5 s6 s7 s8 s9 s10 Hn Hi HA5 Hs7 HS EQ V PB MI ST FR MA ML RC MU WM;
      subst a5; unfold MW, FRC in *.
    -  
      assert (Ei : i = Z.of_nat (length s)) by lia. subst i.
      pose proof (nth_mode s rest (Z.of_nat (length s)) ltac:(lia)) as NB.
      replace (nth (Z.to_nat (Z.of_nat (length s))) (s ++ [0]) 0) with 0 in NB by (rewrite Nat2Z.id; symmetry; apply nth_mode_last).
      pose proof (u8arr_read psegsUS _ _ _ (Z.of_nat (length s)) _ (wa (pmode + Z.of_nat (length s))) MA NB ltac:(lia) eq_refl) as RD.
      dj_hide.
      zstep. clear RD. try (rewrite (unsigned_lit8 0) by lia).
      zstep. br_t G0. clear G0. zstep. br_t G1. clear G1. zstep. br_f G2. clear G2.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      release_frame FR ST sp. zstep. zstep.
      apply evt_done. unfold Q, U_build_mode_SU_post. do 9 eexists. rewrite EQ. cbv beta iota.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
      split; [exact V|]. split; [exact PB|]. split.
      + unfold Stdio.to_bytes. destruct MA as [MB _]. apply (proj1 (bytes_at_app psegsUS _ _ _ _)) in MB. exact (proj1 MB).
      + rewrite Nat2Z.id, firstn_all in RC. exact RC.
    -  
      assert (Hlt : i < Z.of_nat (length s)) by lia.
      set (ch := nth (Z.to_nat i) s 0).
      assert (Hch : 0 < ch < 256).
      { subst ch. apply (proj1 (Forall_forall _ _) HS). apply nth_In. lia. }
      pose proof (nth_mode s rest i ltac:(lia)) as NB. rewrite nth_mode_in in NB by lia. fold ch in NB.
      pose proof (u8arr_read psegsUS _ _ _ i _ (wa (pmode + i)) MA NB ltac:(lia) eq_refl) as RD.
      dj_hide.
      zstep. clear RD. try (rewrite (unsigned_lit8 ch) by lia).
      assert (RWN : ZArmsD.gz_rw (firstn (Z.to_nat (i + 1)) s) =
                    (if ch =? 114 then 1 else if (ch =? 119) || (ch =? 97) then 2 else ZArmsD.gz_rw (firstn (Z.to_nat i) s))).
      { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia. rewrite firstn_snoc by lia. apply gz_rw_snoc. }
       
      assert (TAIL : forall (a6' : word) (mm' : word -> option byte),
        VAT psegsUS mm' vA (set_pc v pcF) -> u8ro psegsUS mm' (mv_prog v) payload -> mem_inv psegsUS mm' ->
        stk psegsUS mm' lo (sp + -96) -> rw_cells psegsUS mm' (sp + -96) FRC ->
        u8arr psegsUS mm' pmode (map (Z_to_bv 8) (s ++ [0]) ++ rest) ->
        rw_cells psegsUS mm' prw [C4 (Z_to_bv 64 (ZArmsD.gz_rw (firstn (Z.to_nat (i + 1)) s)))] ->
        munch MW m mm' -> wmono psegsUS m mm' ->
        evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (sp + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 prw) (Z_to_bv 64 pmode) (Z_to_bv 64 (i + 1))
                             (Z_to_bv 64 113) (Z_to_bv 64 97) (Z_to_bv 64 114) (Z_to_bv 64 119) (Z_to_bv 64 ch) a6' x17
                             (Z_to_bv 64 vA) (Z_to_bv 64 (18446744073709551615 - pmode)) s4 s5 s6 s7 s8 s9 s10 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 (addr! (AddrUS.f_build_mode + 0x18c))) fc None mm' (seg_rom psegsUS))).
      { intros a6' mm' V' PB' MI' ST' FR' MA' RC' MU' WM'. unfold MW, FRC in *.
        dj_hide.
        zstep. zstep. rewrite (Z.mod_small (i + 1) 4294967296) by lia.
        zstep. zstep. zstep. br_t G9. clear G9.
        replace (i + 2) with ((i + 1) + 1) by lia.
        dj_show.
        eapply (IH (i + 1)); try eassumption; try reflexivity; try lia. }
       
      zstep. rewrite !(unsigned_lit8 ch) by lia. rewrite (lts_small 113 ch) by lia.
       
      assert (PL : Z.of_nat (length payload) = mv_prog_len v) by (destruct PRE as (_ & _ & _ & _ & PL & _); exact PL).
      pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
      destruct (Z_le_dec ch 113) as [LE|GT].
      + br_t G0. clear G0. zstep.
        destruct (Z.eq_dec ch 97) as [EA|NA].
        *  
          br_f G1. clear G1. zstep.
          vat_open V. remember (map (Z_to_bv 8) (s ++ [0]) ++ rest) as mb eqn:EMB in MA, ML.
          dj_show. zstep. dj_hide. subst mb.
          lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
            assert (V9 : VAT psegsUS mx vA (set_pc v pcF)) by (vat_close; exact V) end. clear V.
          apply TAIL; try assumption.
          rewrite RWN. replace (ch =? 114) with false by (symmetry; apply Z.eqb_neq; lia).
          replace ((ch =? 119) || (ch =? 97)) with true by (rewrite EA; reflexivity). assumption.
        * br_t G1. clear G1. zstep. br_t G2. clear G2.
          apply TAIL; try assumption.
          rewrite RWN. replace (ch =? 114) with false by (symmetry; apply Z.eqb_neq; lia).
          replace ((ch =? 119) || (ch =? 97)) with false by (symmetry; apply orb_false_iff; split; apply Z.eqb_neq; lia). exact RC.
      + br_f G0. clear G0. zstep. zstep.
        destruct (Z.eq_dec ch 114) as [ER|NR].
        *  
          br_t G1. clear G1.
          vat_open V. remember (map (Z_to_bv 8) (s ++ [0]) ++ rest) as mb eqn:EMB in MA, ML.
          dj_show. zstep. dj_hide. subst mb.
          lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
            assert (V9 : VAT psegsUS mx vA (set_pc v pcF)) by (vat_close; exact V) end. clear V.
          apply TAIL; try assumption.
          rewrite RWN. replace (ch =? 114) with true by (symmetry; apply Z.eqb_eq; exact ER). assumption.
        * br_f G1. clear G1. zstep.
          destruct (Z.eq_dec ch 119) as [EW|NW].
          --  
             br_t G2. clear G2. zstep.
             vat_open V. remember (map (Z_to_bv 8) (s ++ [0]) ++ rest) as mb eqn:EMB in MA, ML.
             dj_show. zstep. dj_hide. subst mb.
             lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
               assert (V9 : VAT psegsUS mx vA (set_pc v pcF)) by (vat_close; exact V) end. clear V.
             apply TAIL; try assumption.
             rewrite RWN. replace (ch =? 114) with false by (symmetry; apply Z.eqb_neq; lia).
             replace ((ch =? 119) || (ch =? 97)) with true by (rewrite EW; reflexivity). assumption.
          -- br_f G2. clear G2. zstep.
             apply TAIL; try assumption.
             rewrite RWN. replace (ch =? 114) with false by (symmetry; apply Z.eqb_neq; lia).
             replace ((ch =? 119) || (ch =? 97)) with false by (symmetry; apply orb_false_iff; split; apply Z.eqb_neq; lia). exact RC.
  Qed.

   
  Lemma bm_finish : forall (s : list Z) (pcF : Z) (rest : list byte) (mm : word -> option byte)
      (ra a0 a1 a2 a3 a4 a5 a6 s4w s5 s6 s7 s8 s9 s10 w : word),
    s4w = Z_to_bv 64 (Z.of_nat (length s)) ->
    (length s <= 7)%nat -> Forall (fun c => 0 < c < 256) s ->
    build_mode_funU (mv_frame_end v) payload (mv_pc v) = (s, ZArmsD.gz_rw s, pcF) ->
    VAT psegsUS mm vA (set_pc v pcF) -> u8ro psegsUS mm (mv_prog v) payload -> mem_inv psegsUS mm ->
    stk psegsUS mm lo (sp + -96) -> rw_cells psegsUS mm (sp + -96) FRC ->
    u8arr psegsUS mm pmode (map (Z_to_bv 8) s ++ rest) -> length (map (Z_to_bv 8) s ++ rest) = 8%nat ->
    rw_cells psegsUS mm prw [C4 w] ->
    munch MW m mm -> wmono psegsUS m mm ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (sp + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 prw) (Z_to_bv 64 pmode) a0 a1 a2 a3 a4 a5 a6 x17
                         (Z_to_bv 64 vA) (Z_to_bv 64 (18446744073709551615 - pmode)) s4w
                         s5 s6 s7 s8 s9 s10 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_build_mode + 0x138))) fc None mm (seg_rom psegsUS)).
  Proof.
    intros s pcF rest mm ra a0 a1 a2 a3 a4 a5 a6 s4w s5 s6 s7 s8 s9 s10 w HS4 Hs7 HS EQ V PB MI ST FR MA ML RC MU WM.
    subst s4w. unfold MW, FRC in *.
    assert (PL : Z.of_nat (length payload) = mv_prog_len v) by (destruct PRE as (_ & _ & _ & _ & PL & _); exact PL).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    assert (ML2 : (length s + length rest = 8)%nat) by (rewrite length_app, length_map in ML; exact ML).
    destruct rest as [|r0 rest']; [cbn in ML2; lia|].
    dj_hide.
     
    zstep. br_f G0. clear G0.
     
    zstep. zstep.
    pose proof (rw_cells_bound _ _ _ _ RC) as RCB. cbn [cells_size csize] in RCB.
    rewrite (Z.mod_small prw 18446744073709551616) by lia. rewrite (land3_mod4 prw) by lia.
     
    pose proof (u8arr_store_ok psegsUS _ _ _ (Z.of_nat (length s)) (Z_to_bv 64 (pmode + Z.of_nat (length s))) MA
                  ltac:(rewrite length_app, length_map; cbn [length]; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    vat_open V. dj_show.
    zstep.
    pose proof (u8arr_write psegsUS _ _ _ (Z.of_nat (length s)) (Z_to_bv 8 0) MA
                  ltac:(rewrite length_app, length_map; cbn [length]; lia)) as MA2.
    assert (UP : upd (map (Z_to_bv 8) s ++ r0 :: rest') (Z.to_nat (Z.of_nat (length s))) (Z_to_bv 8 0)
                 = map (Z_to_bv 8) (s ++ [0]) ++ rest').
    { rewrite Nat2Z.id. rewrite <- (length_map (Z_to_bv 8) s). rewrite upd_mid. rewrite map_app, <- app_assoc. reflexivity. }
    rewrite UP in MA2. clear UP.
    clear MA. store_done. try clear SOK.
     
    zstep. try (br_f G1; clear G1).
     
    assert (ML3 : length (map (Z_to_bv 8) (s ++ [0]) ++ rest') = 8%nat).
    { rewrite length_app, length_map, length_app. cbn [length] in ML2 |- *. lia. }
    remember (map (Z_to_bv 8) (s ++ [0]) ++ rest') as mb eqn:EMB in MA2, ML3.
    zstep. subst mb.
    dj_hide.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    dj_show.
    eapply (bm_scan (length s) 0 s pcF rest'); try eassumption; try reflexivity; try lia.
    f_equal. lia.
  Qed.

   
  Lemma bm_pre_at : forall q, mv_pc v <= q <= mv_frame_end v -> u8_pre vA (set_pc v q) payload.
  Proof.
    intros q Hq. pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    split; [destruct WF; split; cbn; try assumption; unfold zu64; lia|]. cbn. unfold VSIZE in *. repeat split; try assumption; lia.
  Qed.

   
  Lemma bm_loop : forall (j : nat) (pre : list Z) (pc : Z) (rest : list byte) (mm : word -> option byte)
      (ra a0 a1 a2 a3 s4w s5w s9w w : word) (e : Z),
    e = Z.of_nat (length pre) + Z.of_nat (S j) -> e <= 7 ->
    s4w = Z_to_bv 64 e -> s5w = Z_to_bv 64 (Z.of_nat (length pre)) -> s9w = Z_to_bv 64 (e mod 4294967296) ->
    Forall (fun c => 0 < c < 256) pre ->
    (forall ex pc', bm_extrasU (mv_frame_end v) payload pc (S j) = (ex, pc') ->
       build_mode_funU (mv_frame_end v) payload (mv_pc v) = (pre ++ ex, ZArmsD.gz_rw (pre ++ ex), pc')) ->
    mv_pc v <= pc <= mv_frame_end v ->
    VAT psegsUS mm vA (set_pc v pc) -> u8ro psegsUS mm (mv_prog v) payload -> mem_inv psegsUS mm ->
    stk psegsUS mm lo (sp + -96) -> rw_cells psegsUS mm (sp + -96) FRC ->
    u8arr psegsUS mm pmode (map (Z_to_bv 8) pre ++ rest) -> length (map (Z_to_bv 8) pre ++ rest) = 8%nat ->
    rw_cells psegsUS mm prw [C4 w] ->
    munch MW m mm -> wmono psegsUS m mm ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (sp + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 prw) (Z_to_bv 64 pmode) a0 a1 a2 a3 x14 x15 x16 x17
                         (Z_to_bv 64 vA) (Z_to_bv 64 (18446744073709551615 - pmode)) s4w s5w (Z_to_bv 64 135) (Z_to_bv 64 21)
                         (Z_to_bv 64 AddrUS.d_build_mode__extra) s9w
                         (Z_to_bv 64 (18446744073709551615 - AddrUS.d_build_mode__extra)) x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 (addr! (AddrUS.f_build_mode + 0xe0))) fc None mm (seg_rom psegsUS)).
  Proof.
    induction j as [|j IH]; intros pre pc rest mm ra a0 a1 a2 a3 s4w s5w s9w w e He He7 HS4 HS5 HS9 HS HM Hpc
      V PB MI ST FR MA ML RC MU WM; subst s4w s5w s9w e; unfold MW, FRC in *;
      (assert (PL : Z.of_nat (length payload) = mv_prog_len v) by (destruct PRE as (_ & _ & _ & _ & PL & _); exact PL));
      pose proof (bytes_at_bound _ _ _ _ PB) as PBB;
      (assert (ML2 : (length pre + length rest = 8)%nat) by (rewrite length_app, length_map in ML; exact ML));
      (destruct rest as [|r0 rest']; [cbn in ML2; lia|]); cbn [length] in ML2.
    -  
      dj_hide.
       
      zstep. dj_show. zstep.
      remember (map (Z_to_bv 8) pre ++ r0 :: rest') as mb eqn:EMB in MA, ML.
      call (dsl_u8_spec vA (set_pc v pc) payload); [exact V| exact PB| exact MI| apply bm_pre_at; lia |].
      subst mb.
      clear V. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn. vmcbn_in PC.
      destruct (obyte (mv_frame_end v) payload pc) as [c pc3] eqn:H3. cbn [fst snd] in PC |- *.
      pose proof (obyte_range (mv_frame_end v) payload pc ltac:(lia)) as [R3 P3]. rewrite H3 in R3, P3. cbn [fst snd] in R3, P3.
      rename PC into V. clear POST. rename MI0 into MI.
      vat_open V.
      pose proof (Z.mod_pos_bound c 21 ltac:(lia)) as B21.
      dj_hide.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (mod21_rcp c) by lia.
       
      zstep. br_f G0. clear G0. zstep. br_f G1. clear G1.
       
      zstep.
      pose proof (ro_bytes_at psegsUS _ AddrUS.d_build_mode__extra (map (Z_to_bv 8) ZArmsD.GZ_EXTRA) MI
                    ltac:(lia) ltac:(vm_compute; congruence) extra_ro) as BT.
      pose proof (u8ro_read psegsUS _ _ _ (c mod 21) _ (wa (AddrUS.d_build_mode__extra + c mod 21)) BT
                    (extra_nth (c mod 21) ltac:(lia)) ltac:(lia) eq_refl) as RD.
      zstep. clear RD BT.
       
      zstep. zstep.
       
      pose proof (extra_range (c mod 21) ltac:(lia)) as XR.
      pose proof (u8arr_store_ok psegsUS _ _ _ (Z.of_nat (length pre)) (Z_to_bv 64 (pmode + Z.of_nat (length pre))) MA
                    ltac:(rewrite length_app, length_map; cbn [length]; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
      dj_show.
      zstep. rewrite (le1_byte (Prelim.znth ZArmsD.GZ_EXTRA (c mod 21))) by lia.
      pose proof (u8arr_write psegsUS _ _ _ (Z.of_nat (length pre)) (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_EXTRA (c mod 21))) MA
                    ltac:(rewrite length_app, length_map; cbn [length]; lia)) as MA2.
      assert (UP : upd (map (Z_to_bv 8) pre ++ r0 :: rest') (Z.to_nat (Z.of_nat (length pre)))
                     (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_EXTRA (c mod 21)))
                   = map (Z_to_bv 8) (pre ++ [Prelim.znth ZArmsD.GZ_EXTRA (c mod 21)]) ++ rest').
      { rewrite Nat2Z.id. rewrite <- (length_map (Z_to_bv 8) pre). rewrite upd_mid. rewrite map_app, <- app_assoc. reflexivity. }
      rewrite UP in MA2. clear UP.
      clear MA. store_done. try clear SOK.
      dj_hide.
       
      zstep. br_f G2. clear G2.
      dj_show.
      eapply (bm_finish (pre ++ [Prelim.znth ZArmsD.GZ_EXTRA (c mod 21)]) pc3 rest'); try eassumption; try reflexivity; try lia.
      all: try (f_equal; rewrite length_app; cbn [length]; lia).
      all: try (rewrite length_app; cbn [length]; lia).
      all: try (apply Forall_app; split; [exact HS| constructor; [lia| constructor]]).
      all: try (apply HM; rewrite bm_extrasU_S, H3; reflexivity).
      all: try (vat_close; exact V).
      all: try (rewrite length_app, length_map, length_app; cbn [length]; lia).
    -  
      lazymatch type of IH with ?T => assert (IHb : BOX T) by exact IH end. clear IH.
      assert (HL5 : Z.of_nat (length pre) <= 5) by lia.
      lazymatch type of He7 with ?T => assert (He7b : BOX T) by exact He7 end. clear He7.
      dj_hide.
      zstep. dj_show. zstep.
      remember (map (Z_to_bv 8) pre ++ r0 :: rest') as mb eqn:EMB in MA, ML.
      call (dsl_u8_spec vA (set_pc v pc) payload); [exact V| exact PB| exact MI| apply bm_pre_at; lia |].
      subst mb.
      clear V. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn. vmcbn_in PC.
      destruct (obyte (mv_frame_end v) payload pc) as [c pc3] eqn:H3. cbn [fst snd] in PC |- *.
      pose proof (obyte_range (mv_frame_end v) payload pc ltac:(lia)) as [R3 P3]. rewrite H3 in R3, P3. cbn [fst snd] in R3, P3.
      rename PC into V. clear POST. rename MI0 into MI.
      vat_open V.
      pose proof (Z.mod_pos_bound c 21 ltac:(lia)) as B21.
      dj_hide.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (mod21_rcp c) by lia.
      zstep. br_f G0. clear G0. zstep. br_f G1. clear G1.
      zstep.
      pose proof (ro_bytes_at psegsUS _ AddrUS.d_build_mode__extra (map (Z_to_bv 8) ZArmsD.GZ_EXTRA) MI
                    ltac:(lia) ltac:(vm_compute; congruence) extra_ro) as BT.
      pose proof (u8ro_read psegsUS _ _ _ (c mod 21) _ (wa (AddrUS.d_build_mode__extra + c mod 21)) BT
                    (extra_nth (c mod 21) ltac:(lia)) ltac:(lia) eq_refl) as RD.
      zstep. clear RD BT.
      zstep. zstep.
      pose proof (extra_range (c mod 21) ltac:(lia)) as XR.
      pose proof (u8arr_store_ok psegsUS _ _ _ (Z.of_nat (length pre)) (Z_to_bv 64 (pmode + Z.of_nat (length pre))) MA
                    ltac:(rewrite length_app, length_map; cbn [length]; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
      dj_show.
      zstep. rewrite (le1_byte (Prelim.znth ZArmsD.GZ_EXTRA (c mod 21))) by lia.
      pose proof (u8arr_write psegsUS _ _ _ (Z.of_nat (length pre)) (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_EXTRA (c mod 21))) MA
                    ltac:(rewrite length_app, length_map; cbn [length]; lia)) as MA2.
      assert (UP : upd (map (Z_to_bv 8) pre ++ r0 :: rest') (Z.to_nat (Z.of_nat (length pre)))
                     (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_EXTRA (c mod 21)))
                   = map (Z_to_bv 8) (pre ++ [Prelim.znth ZArmsD.GZ_EXTRA (c mod 21)]) ++ rest').
      { rewrite Nat2Z.id. rewrite <- (length_map (Z_to_bv 8) pre). rewrite upd_mid. rewrite map_app, <- app_assoc. reflexivity. }
      rewrite UP in MA2. clear UP.
      clear MA. store_done. try clear SOK.
      dj_hide.
       
      unfold BOX in He7b.
      zstep. br_t G2. clear G2.
      dj_show.
      unfold BOX in IHb.
      eapply IHb with (pre := pre ++ [Prelim.znth ZArmsD.GZ_EXTRA (c mod 21)]) (pc := pc3) (rest := rest')
                     (e := Z.of_nat (length pre) + Z.of_nat (S (S j))); try eassumption; try reflexivity; try lia.
      all: try (rewrite length_app; cbn [length]; lia).
      all: try (f_equal; rewrite length_app; cbn [length]; lia).
      all: try (apply Forall_app; split; [exact HS| constructor; [lia| constructor]]).
      all: try (intros ex pc' HX; rewrite <- app_assoc; apply HM; rewrite bm_extrasU_S, H3; cbv beta iota; rewrite HX; reflexivity).
      all: try (vat_close; exact V).
      all: try (rewrite length_app, length_map, length_app; cbn [length]; lia).
  Qed.
End BM.

 
Lemma U_build_mode_SU_proof : U_build_mode_SU_stmt.
Proof.
  unfold U_build_mode_SU_stmt. intros until x31.
  intros V PB MI PRE MBL MC RC RAL PM0 PM8 SMV SRV SMR SMP SRP SMF SRF ST LO SEPV SEPP.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (u8arr_of_rw_cells _ _ _ _ _ MC) as MA. clear MC.
  pose proof (munch_refl [(vA + 16, vA + 24); (pmode, pmode + 8); (prw, prw + 4); (sp - 96, sp)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  vat_open V.
  unfold SU_BUILD_MODE.
   
  zstep. carve_frame 96%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsUS mx vA v) by (vat_close; exact V) end. clear V.
  call (dsl_u8_spec vA v payload); [exact V1| exact PB| exact MI| exact PRE|].
  clear V1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn_in PC.
  destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [b pc1] eqn:H1. cbn [fst snd] in PC |- *.
  pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
  rename PC into V. clear POST. rename MI0 into MI.
   
  dj_hide.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (mod5_rcp b) by lia.
   
  zstep. dj_show. zstep.
  match type of V with VAT psegsUS _ _ ?vv => set (v1 := vv) in V end.
  call (dsl_u8_spec vA v1 payload); [exact V| exact PB| exact MI| |].
  { subst v1. destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [destruct A1; split; cbn; try assumption; unfold zu64; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
  clear V. subst v1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn. vmcbn_in PC.
  destruct (obyte (mv_frame_end v) payload pc1) as [nx pc2] eqn:H2. cbn [fst snd] in PC |- *.
  pose proof (obyte_range (mv_frame_end v) payload pc1 ltac:(lia)) as [R2 P2]. rewrite H2 in R2, P2. cbn [fst snd] in R2, P2.
  rename PC into V. clear POST. rename MI0 into MI.
  vat_open V.
  pose proof (Z.mod_pos_bound b 5 ltac:(lia)) as B5.
  dj_hide.
   
  zstep. zstep. zstep.
  zstep. br_f G0. clear G0.
   
  zstep. zstep.
  destruct (Z.eq_dec (b mod 5) 3) as [B3|N3].
  2: { br_t G1. clear G1.
       zstep. br_f G2. clear G2.
        
       pose proof (ro_bytes_at psegsUS _ AddrUS.d_build_mode__base (map (Z_to_bv 8) ZArmsD.GZ_BASE) MI
                     ltac:(lia) ltac:(vm_compute; congruence) base_ro) as BT.
       pose proof (u8ro_read psegsUS _ _ _ (b mod 5) _ (wa (AddrUS.d_build_mode__base + b mod 5)) BT (base_nth (b mod 5) ltac:(lia)) ltac:(lia) eq_refl) as RD.
       zstep. clear RD BT.
        
       pose proof (u8arr_store_ok psegsUS _ _ _ 0 (Z_to_bv 64 pmode) MA ltac:(rewrite MBL; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
       dj_show.
       zstep. rewrite (le1_byte (Prelim.znth ZArmsD.GZ_BASE (b mod 5))) by (apply base_range; lia).
       pose proof (u8arr_write psegsUS _ _ _ 0 (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE (b mod 5))) MA ltac:(rewrite MBL; lia)) as MA2.
       rewrite Z.add_0_r in MA2.    
       clear MA. store_done. try clear SOK.
       dj_hide.
        
       zstep. zstep. zstep. zstep. zstep. rewrite (q7_rcp nx) by lia.
       zstep. zstep. zstep. rewrite (mod7_rcp nx) by lia.
        
       zstep. rewrite (lxor_ones64 pmode) by lia.
       zstep.
       pose proof (Z.mod_pos_bound nx 7 ltac:(lia)) as N7.
       destruct (Z.eq_dec (nx mod 7) 0) as [Z7|NZ7].
       2: { br_f G3. clear G3.
             
            zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
             
            destruct mb as [|m0b mbt]; [cbn in MBL; discriminate|].
            change (upd (m0b :: mbt) (Z.to_nat 0) (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE (b mod 5))))
              with (map (Z_to_bv 8) [Prelim.znth ZArmsD.GZ_BASE (b mod 5)] ++ mbt) in MA2.
            pose proof (base_pos (b mod 5) ltac:(clear - B5; lia) N3) as BP.
            dj_show.
            eapply bm_loop with (j := (Z.to_nat (nx mod 7) - 1)%nat) (pre := [Prelim.znth ZArmsD.GZ_BASE (b mod 5)]) (pc := pc2)
                                (e := 1 + nx mod 7); try eassumption; try reflexivity.
            all: try (clear - N7 NZ7; cbn [length]; lia).
            all: try (clear - P1 P2; lia).
            all: try (constructor; [exact BP| constructor]).
            all: try (intros ex pc' HX;
                      rewrite (bm_model _ _ _ _ _ _ _ ex pc' H1 H2
                                 ltac:(replace (Z.to_nat (nx mod 7)) with (S (Z.to_nat (nx mod 7) - 1)) by (clear - N7 NZ7; lia);
                                       exact HX));
                      replace (Prelim.znth ZArmsD.GZ_BASE (b mod 5) =? 0) with false
                        by (symmetry; apply Z.eqb_neq; clear - BP; lia);
                      reflexivity).
            all: try (vat_close; exact V).
            all: try (cbn [length app map] in MBL |- *; clear - MBL; lia).
            }
        
       br_t G3. clear G3.
       destruct mb as [|m0b mbt]; [cbn in MBL; discriminate|].
       change (upd (m0b :: mbt) (Z.to_nat 0) (Z_to_bv 8 (Prelim.znth ZArmsD.GZ_BASE (b mod 5))))
         with (map (Z_to_bv 8) [Prelim.znth ZArmsD.GZ_BASE (b mod 5)] ++ mbt) in MA2.
       pose proof (base_pos (b mod 5) ltac:(clear - B5; lia) N3) as BP.
       dj_show.
       eapply bm_finish with (s := [Prelim.znth ZArmsD.GZ_BASE (b mod 5)]) (pcF := pc2); try eassumption; try reflexivity.
       all: try (clear; cbn [length]; lia).
       all: try (rewrite (bm_model _ _ _ _ _ _ _ [] pc2 H1 H2 ltac:(rewrite Z7; reflexivity));
                 replace (Prelim.znth ZArmsD.GZ_BASE (b mod 5) =? 0) with false
                   by (symmetry; apply Z.eqb_neq; clear - BP; lia);
                 reflexivity).
       all: try (constructor; [exact BP| constructor]).
       all: try (vat_close; exact V).
       all: try (cbn [length app map] in MBL |- *; clear - MBL; lia). }
   
  br_f G1. clear G1.
  assert (BZ : Prelim.znth ZArmsD.GZ_BASE (b mod 5) = 0) by (rewrite B3; reflexivity).
  zstep. zstep.
  zstep. zstep. zstep. zstep. rewrite (q7_rcp nx) by lia.
  zstep. zstep. zstep. rewrite (mod7_rcp nx) by lia.
  zstep. rewrite (lxor_ones64 pmode) by lia.
  zstep.
  pose proof (Z.mod_pos_bound nx 7 ltac:(lia)) as N7.
  change mb with (map (Z_to_bv 8) [] ++ mb) in MA, MBL.
  destruct (Z.eq_dec (nx mod 7) 0) as [Z7|NZ7].
  2: { br_f G3. clear G3.
       zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
       dj_show.
       eapply bm_loop with (j := (Z.to_nat (nx mod 7) - 1)%nat) (pre := []) (pc := pc2) (e := nx mod 7);
         try eassumption; try reflexivity.
       all: try (clear - N7 NZ7; cbn [length]; lia).
       all: try (clear - P1 P2; lia).
       all: try (intros ex pc' HX;
                 rewrite (bm_model _ _ _ _ _ _ _ ex pc' H1 H2
                            ltac:(replace (Z.to_nat (nx mod 7)) with (S (Z.to_nat (nx mod 7) - 1)) by (clear - N7 NZ7; lia);
                                  exact HX));
                 rewrite BZ; reflexivity).
       all: try (apply Forall_nil).
       all: try (vat_close; exact V).
       }
  br_t G3. clear G3.
  dj_show.
  eapply bm_finish with (s := []) (pcF := pc2); try eassumption; try reflexivity.
  all: try (clear; cbn [length]; lia).
  all: try (rewrite (bm_model _ _ _ _ _ _ _ [] pc2 H1 H2 ltac:(rewrite Z7; reflexivity)); rewrite BZ; reflexivity).
  all: try (apply Forall_nil).
  all: try (vat_close; exact V).
Qed.
