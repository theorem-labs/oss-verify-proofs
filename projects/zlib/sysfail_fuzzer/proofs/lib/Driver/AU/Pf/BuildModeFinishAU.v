(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeScanAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require BuildModeBuffer.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Finish.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state -> Prop) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Variables mode rw:Z.
  #[local] Abbreviation ev m off r := (evtF psegsAUS R Q (MS r F (wz (addr! (AddrAUS.f_build_mode+off))) fc None m (seg_rom psegsAUS))).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
  #[local] Abbreviation before n := (mkR x1 x2 x3 x4 x5 x6 x7 (wz rw) (wz mode) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz SHB) (wz (18446744073709551615-mode)) (wz n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  #[local] Abbreviation after_nul n := (mkR x1 x2 x3 x4 x5 x6 x7 (wz rw) (wz mode) (wz (mode+n)) (wz 0) x12 x13 x14 x15 x16 x17 x18 (wz SHB) (wz (18446744073709551615-mode)) (wz n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).

  Lemma terminate m n pre old tail :
    0<=mode<2^47 -> 0<=n<=7 -> 0<=rw<2^47 -> rw mod 4=0 -> mem_inv psegsAUS m ->
    u8arr psegsAUS m mode (pre++old::tail) -> n=Z.of_nat (length pre) -> rng R (mode+n) 1 -> rng R (shadow_of (mode+n)) 1 ->
    ov_read_bytes psegsAUS m (wz (shadow_of (mode+n))) 1=Some [Z_to_bv 8 0] -> image_range ->
    (forall m',u8arr psegsAUS m' mode (pre++Z_to_bv 8 0::tail) -> munch [(mode+n,mode+n+1)] m m' ->
      wmono psegsAUS m m' -> mem_inv psegsAUS m' -> ev m' 0x1c8 (after_nul n)) ->
    ev m 0x1a8 (before n).
  Proof.
    intros pos size rwpos align inv bytes offset data shade sh image K.
    destruct (BuildModeBuffer.append psegsAUS m mode n 0 pre old tail inv bytes offset ltac:(lia))
      as (writable & changed & writes & mono & memory).
    unfold shadow_of in *. zstep. brF_f nowrap. do 5 zstep. if_false. zstep. rewrite build_mode_siteSU_proof.land3_mod4 by lia. zstep. eapply K;eassumption.
  Qed.

  #[local] Abbreviation after_init n tmp :=
    (let value:=wz mode in let index:=wz 1 in mkR x1 x2 x3 x4 tmp x6 x7 (wz rw) (wz mode) value (wz (shadow_of rw)) index (wz 113) (wz 97) (wz (Z.land rw 7+3)) (wz 114) (wz 119) x18 (wz SHB) (wz (18446744073709551615-mode)) (wz n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Lemma initialize m n old k :
    0<=mode<2^47 -> 0<=rw<2^47 -> rw mod 4=0 -> (k=0 \/ (1<=k<=7 /\ rw mod 8+3<k)) ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m rw [C4 old] -> rng R rw 4 -> rng R (shadow_of rw) 1 ->
    ov_read_bytes psegsAUS m (wz (shadow_of rw)) 1=Some [Z_to_bv 8 k] -> image_range ->
    (forall m' tmp,rw_cells psegsAUS m' rw [C4 (wz 0)] -> munch [(rw,rw+4)] m m' -> wmono psegsAUS m m' ->
      mem_inv psegsAUS m' -> ev m' 0x200 (after_init n tmp)) -> ev m 0x1c8 (after_nul n).
  Proof.
    intros pos rwpos align valid inv cell data shade sh image K.
    pose proof (munch_refl [(rw,rw+4)] m) as mu. pose proof (wmono_refl psegsAUS m) as wm.
    unfold shadow_of in *. zstep. if_false. do 5 zstep. destruct valid as [->|(small & allowed)]. 
    - if_false. do 8 zstep. eapply K;eassumption.
    - rewrite ASegKitA.sxb_small by lia. brF_t partial. do 2 zstep. rewrite ASegKitA.lts_land7p3_20 by lia. do 8 zstep. eapply K;eassumption.
  Qed.

  Local Notation edits := [(mode,mode+16);(rw,rw+4)].

  Lemma shadow_after m m' a len z :
    amem_rng mode 16 -> amem_rng rw 4 -> amem_rng a len -> 0<len ->
    bytes_at psegsAUS m (shadow_of a) [Z_to_bv 8 z] -> munch edits m m' ->
    ov_read_bytes psegsAUS m' (wa (shadow_of a)) 1=Some [Z_to_bv 8 z].
  Proof.
    intros buffer cell ordinary positive initial changed.
    assert (protected:disjoint_from edits (shadow_of a) 1).
    { cbn [disjoint_from]. split;[eapply (shadow_apart_or a len mode 16 a);try eassumption;lia|].
      split;[eapply (shadow_apart_or a len rw 4 a);try eassumption;lia|exact I]. }
    pose proof (bytes_at_transport psegsAUS edits m m' _ _ initial changed protected) as bytes.
    eapply (u8ro_read psegsAUS m' _ _ 0 _ _ bytes);[reflexivity|lia|rewrite Z.add_0_r;reflexivity].
  Qed.

  #[local] Abbreviation scan_regs n value tmp idx :=
    (BuildModeScanAU.regs x1 x2 x3 x4 x6 x7 x18 (wz n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 mode rw value tmp idx).

  Theorem scan_string m n body old rest previous k :
    n=Z.of_nat (length body) -> n<=7 -> Forall (fun c=>0<c<256) body ->
    Z.of_nat (length (map (Z_to_bv 8) body ++ old::rest))<=16 ->
    amem_rng mode 16 -> amem_rng rw 4 -> mode mod 8=0 -> rw mod 4=0 ->
    (mode+16<=rw \/ rw+4<=mode) -> (k=0 \/ (1<=k<=7 /\ rw mod 8+3<k)) ->
    mem_inv psegsAUS m -> image_range -> rng R mode 16 -> rng R (shadow_of mode) 1 ->
    rng R rw 4 -> rng R (shadow_of rw) 1 ->
    bytes_at psegsAUS m (shadow_of mode) [Z_to_bv 8 0] ->
    bytes_at psegsAUS m (shadow_of rw) [Z_to_bv 8 k] ->
    u8arr psegsAUS m mode (map (Z_to_bv 8) body ++ old::rest) -> rw_cells psegsAUS m rw [C4 previous] ->
    (forall m' index, u8arr psegsAUS m' mode (map (Z_to_bv 8) body ++ Z_to_bv 8 0::rest) ->
       rw_cells psegsAUS m' rw [C4 (wz (ZArmsD.gz_rw body))] -> munch edits m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       ev m' 0x278 (scan_regs n (wz 0) (wz 0) index)) -> ev m 0x1a8 (before n).
  Proof.
    intros count size chars cap area field aligned align separate allowed inv image mode_rng mode_s rw_rng rw_s
      mode_shadow rw_shadow initial cell K.
    assert (bounds:0<=mode /\ mode+16<=2^47 /\ 0<=rw /\ rw+4<=2^47)
      by (unfold amem_rng,SHB,HIGHMEM_LO in *;intuition lia).
    assert (same:forall i,0<=i<=7 -> shadow_of (mode+i)=shadow_of mode)
      by (intros;rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
    assert (wn:sub_fp [(mode+n,mode+n+1)] edits) by (unfold sub_fp;cbn [outside];intros;intuition lia).
    assert (wr:sub_fp [(rw,rw+4)] edits) by (unfold sub_fp;cbn [outside];tauto).
    eapply terminate with (pre:=map (Z_to_bv 8) body) (old:=old) (tail:=rest);try eassumption;try lia.
    - rewrite length_map;exact count.
    - eapply rng_sub;[exact mode_rng|lia|lia].
    - rewrite same by lia;exact mode_s.
    - rewrite same by lia. eapply shadow_after;[exact area|exact field|exact area|lia|exact mode_shadow|apply munch_refl].
    - intros mz buf wzr mono_z inv_z. pose proof (munch_weaken _ _ _ _ wn wzr) as part.
      assert (other:rw_cells psegsAUS mz rw [C4 previous]).
      { eapply rw_cells_transport;[exact cell|exact wzr|exact mono_z|cbn;intuition lia]. }
      eapply initialize with (k:=k) (old:=previous);try eassumption;try lia.
      + eapply shadow_after;[exact area|exact field|exact field|lia|exact rw_shadow|exact part].
      + intros ms tmp initial_rw initialize_rw mono_i inv_i.
        assert (total:munch edits m ms) by (eapply munch_trans;[exact part|eapply munch_weaken;[exact wr|exact initialize_rw]]).
        pose proof (BuildModeScanAU.walk R Q F fc x1 x2 x3 x4 x6 x7 x18 (wz n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 mode rw body 0 0 ms tmp) as run.
        rewrite Z.add_0_r in run. apply run;try eassumption;try lia.
        * intros mx writes. exists k. split;[exact allowed|].
          eapply shadow_after;[exact area|exact field|exact field|lia|exact rw_shadow|].
          eapply munch_trans;[exact total|eapply munch_weaken;[exact wr|exact writes]].
        * intros mx j ch writes index. change (0+Z.of_nat j) with (Z.of_nat j).
          assert (idx:0<=Z.of_nat j<=n).
          { assert (member:(j<length (body++[0%Z]))%nat) by (apply nth_error_Some;congruence). rewrite length_app in member. cbn [length] in member. lia. }
          cbv zeta. rewrite same by lia. split;[eapply rng_sub;[exact mode_rng|lia|lia]|].
          split;[exact mode_s|]. split.
          { eapply shadow_after;[exact area|exact field|exact area|lia|exact mode_shadow|].
            eapply munch_trans;[exact total|eapply munch_weaken;[exact wr|exact writes]]. }
          assert (allrw:munch [(rw,rw+4)] mz mx) by (eapply munch_trans;eassumption).
          destruct buf as (buf & writable).
          assert (keep:u8ro psegsAUS mx mode (map (Z_to_bv 8) body++Z_to_bv 8 0::rest)).
          { eapply u8ro_transport;[exact buf|exact allrw|]. cbn [disjoint_from]. rewrite length_app in cap |- *. cbn [length] in cap |- *. intuition lia. }
          eapply (u8ro_read psegsAUS mx _ _ (Z.of_nat j) _ _ keep);[|lia|reflexivity].
          rewrite Nat2Z.id. replace (map (Z_to_bv 8) body++Z_to_bv 8 0::rest)
            with (map (Z_to_bv 8) (body++[0])++rest) by (rewrite map_app,<-app_assoc;reflexivity).
          rewrite nth_error_app1;[rewrite nth_error_map,index;reflexivity|rewrite length_map;apply nth_error_Some;congruence].
        * intros mx idx final_rw writes mono_s inv_s. apply K.
          { eapply u8arr_transport;[exact buf|eapply munch_trans;eassumption|eapply wmono_trans;eassumption|].
            cbn [disjoint_from]. rewrite length_app in cap |- *. cbn [length] in cap |- *. intuition lia. }
          { exact final_rw. }
          { eapply munch_trans;[exact total|eapply munch_weaken;[exact wr|exact writes]]. }
          { eapply wmono_trans;[exact mono_z|eapply wmono_trans;eassumption]. }
          { exact inv_s. }
  Qed.
End Finish.
