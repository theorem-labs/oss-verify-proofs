(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zlib_iface Zh_kit Z_ikit Z_dinit_kit Z_ireset2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface InflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [split a cell list after the cells that cover the first k bytes] *)
Ltac g_split_cells cs k :=
  lazymatch k with
  | O => constr:((@nil cell, cs))
  | _ =>
      lazymatch cs with
      | ?c :: ?cs' =>
          let sz := eval cbv beta iota delta [csize] in (csize c) in
          let k' := eval vm_compute in (k - sz)%nat in
          let r := g_split_cells cs' k' in
          lazymatch r with (?p, ?q) => constr:((c :: p, q)) end
      end
  end.

(* [merge the cells of H that cover the bytes off .. off + n into one CB n cell, for a store of that width] *)
Ltac g_merge_at H off n :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let r := g_split_cells cs off in
      lazymatch r with
      | (?pre, ?rest) =>
          let r2 := g_split_cells rest n in
          lazymatch r2 with
          | (?mid, ?post) =>
              apply (rw_cells_merge segs m A pre mid post) in H;
              cbn [cells_size csize cells_bytes cbytes app Nat.add] in H
          end
      end
  end.

(* [split the CB cell of H that starts at byte off into CB cells of the given sizes] *)
Ltac g_split_at H off sizes :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let r := g_split_cells cs off in
      lazymatch r with
      | (?pre, CB ?n ?junk :: ?post) =>
          apply (rw_cells_split_CB segs m A pre n junk post sizes) in H; [|reflexivity];
          cbn [mk_CB_cells app] in H
      end
  end.

Lemma g_le8_mode_last : le8 (wz 16180) = le4 (wz 16180) ++ le4 (wz 0).
Proof. rewrite le8_Z, !le4_Z. cbn [Z_to_le_bytes app]. repeat (apply f_equal2; [apply bv_eq; vm_compute; reflexivity|]). reflexivity. Qed.
Lemma g_le8_hd_flags : le8 (wz 18446744069414584320) = le4 (wz 0) ++ le4 (wz (-1)).
Proof. rewrite le8_Z, !le4_Z. cbn [Z_to_le_bytes app]. repeat (apply f_equal2; [apply bv_eq; vm_compute; reflexivity|]). reflexivity. Qed.
Lemma g_le8_00 : le8 (wz 0) = le4 (wz 0) ++ le4 (wz 0).
Proof. rewrite le8_Z, !le4_Z. cbn [Z_to_le_bytes app]. repeat (apply f_equal2; [apply bv_eq; vm_compute; reflexivity|]). reflexivity. Qed.
Lemma g_le8_sane_back : le8 (wz 18446744069414584321) = le4 (wz 1) ++ le4 (wz (-1)).
Proof. rewrite le8_Z, !le4_Z. cbn [Z_to_le_bytes app]. repeat (apply f_equal2; [apply bv_eq; vm_compute; reflexivity|]). reflexivity. Qed.

(* [the state inflateReset leaves on its wbits = reqbits arm, the reqwrap cell being 5] *)
Definition irg_st (s : inflate_state) : inflate_state :=
  iset_back (iset_sane (iset_next (iset_distcode (iset_lencode (iset_bits (iset_hold (iset_head (iset_dmax
    (iset_flags (iset_havedict (iset_last (iset_mode (iset_total (iset_wnext (iset_whave (iset_wsize (iset_wrap s 5) 0) 0) 0) 0)
       HEAD) 0) 0) (-1)) 32768) 0) 0) 0) (CDyn 0)) (CDyn 0)) 0) 1) (-1).

(* [the z_stream's 112 bytes, one cell per access width] *)
Definition irg_strm (As : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (wmsg wopq wdt : word) (p3 : list byte) (wad wrs : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 wmsg; C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 wopq; C4 wdt; CB 4 p3; C8 wad; C8 wrs].

Definition iresetG_post (L : ilay) (s : inflate_state) (lo : Z) (ni ai no ao : Z) (p1 p2 : list byte) (wopq : word) (p3 : list byte) (wrs : word)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (il_S L, il_S L + 112); (il_As L, il_As L + 168); (il_As L + 7160, il_As L + 7168)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (il_S L) (irg_strm (il_As L) ni ai 0 no ao 0 p1 p2 (wz 0) wopq (wz 0) p3 (wz 1) wrs)
    /\ isA m' L (irg_st s)
    /\ isT m' L (irg_st s).

Lemma iresetG_spec : forall (L : ilay) (s : inflate_state) (lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte)
    (wmsg wopq wdt : word) (p3 : list byte) (wad wrs : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> 0x5c000 <= lo ->
  rw_cells psegs m (il_S L) (irg_strm (il_As L) ni ai ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs) ->
  isA m L s -> isT m L s ->
  HEAD <= is_mode s <= SYNC -> is_wbits s = 15 ->
  bv_unsigned sp <= il_S L -> il_S L + 112 < 2^63 -> 0 < il_As L -> il_As L + 7176 <= lo ->
  mem_inv psegs m ->
  evt psegs (iresetG_post L s lo ni ai no ao p1 p2 wopq p3 wrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (il_S L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_INFLATERESET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS GA GT RM WB SPS S63 As0 As1 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (il_S L, il_S L + 112); (il_As L, il_As L + 168); (il_As L + 7160, il_As L + 7168)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold irg_strm, zs_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  open_isA GA. rewrite WB in GA. open_isT GT.
  assert (LP : length padT = 4%nat) by (destruct GT as [[W _] _]; cbn [cells_wf cell_wf] in W; intuition).
  unfold HEAD, SYNC in RM.
  unfold Z_INFLATERESET. carve_frame 32%nat STK.
  (* 0x1cc6c: the frame, the five pointer tests *)
  do 8 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
  (* 0x1ccc4: the mode range *)
  do 6 zs. rewrite ?(swrap32_sub _ 16180) by (try reflexivity; lia). br_false.
  (* 0x1ccdc: reqbits = wbits; 0x1cd28: wrap := reqwrap, wsize = whave = 0, wnext = 0 *)
  do 3 zs. br_true.
  do 2 zs. g_merge_at GA 72%nat 8%nat. do 2 zs.
  (* 0x1cd38: inflateResetKeep's inflateStateCheck *)
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false.
  do 4 zs. rewrite ?(swrap32_sub _ 16180) by (try reflexivity; lia). br_false.
  (* 0x1cd60: the stream's totals, msg, data_type, adler *)
  do 10 zs. br_false.
  do 3 zs.
  (* 0x1cd94: the state's stores *)
  do 11 zs.
  g_merge_at GA 8%nat 8%nat. zs.
  g_merge_at GA 24%nat 8%nat. zs.
  do 3 zs.
  g_merge_at GT 0%nat 8%nat. zs.
  (* 0x1cdd8: the epilogue *)
  do 5 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. unfold iresetG_post. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [unfold irg_strm, zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|].
  split.
  - unfold isA. eapply rw_cells_recast; [exact GA| unfold isA_cells; cbn [cells_wf cell_wf]; repeat split|].
    unfold isA_cells, irg_st. ired. cbn [cp_addr win_addr]. rewrite WB.
    cbn [cells_bytes cbytes]. unfold HEAD.
    rewrite g_le8_mode_last, g_le8_hd_flags, g_le8_00.
    rewrite <- !app_assoc. rewrite !Z.mul_0_r, !Z.add_0_r. reflexivity.
  - exists padT. eapply rw_cells_recast; [exact GT| unfold isT_cells; cbn [cells_wf cell_wf]; repeat split; exact LP|].
    unfold isT_cells, irg_st. ired.
    cbn [cells_bytes cbytes]. rewrite g_le8_sane_back.
    rewrite <- !app_assoc. reflexivity.
Qed.
