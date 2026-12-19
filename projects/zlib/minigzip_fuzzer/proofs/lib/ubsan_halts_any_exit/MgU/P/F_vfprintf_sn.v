(* gzio c3: musl's vfprintf (gzio 0x28db4) on vsnprintf's FILE.  The FILE has no buffer (buf_size 0), so
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (inv3) *)
   vfprintf runs printf_core into its own 80-byte buffer and flushes it with f->write(f, 0, 0) = sn_write; the
   lock is -1, so no locking.  Submission 5's proof for stderr (P/MgU.P.F_fprintf.v, vfprintf_stderr_proof) is the
   template: the same code path, with the snprintf sink (P/MgU.P.F_snsink5.v) for stderr's and sn_write's flush
   (P/MgU.P.F_sn_flush.v) for __stdio_write's.  The text is the pieces' (MgU.P.Printf_sn.printf_model_sn), at most 80 bytes;
   %e/%f/%g go through [FPP] and the fmt_fp contract [fpcall_stmt], a hypothesis per call. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import SFModel Arr SysStep Image FP ITree Nodes Decode Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad PrintfModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_lib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_memset.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_fwritex.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_printf_core.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_towrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_vfprintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_sn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_snsink5.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_sn_flush.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require ZBridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Local Ltac clear_big := repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => clear H
  | H : ro_cells _ _ _ _ |- _ => clear H
  | H : bytes_at _ _ _ _ |- _ => clear H
  | H : u8arr _ _ _ _ |- _ => clear H
  | H : u32arr _ _ _ _ |- _ => clear H
  | H : u64arr _ _ _ _ |- _ => clear H
  | H : u8ro _ _ _ _ |- _ => clear H
  | H : stk _ _ _ _ |- _ => clear H
  | H : munch _ _ _ |- _ => clear H
  | H : wmono _ _ _ |- _ => clear H
  | H : mem_inv _ _ |- _ => clear H
  end.
Local Ltac tslia ::= first [ exact I | clear_big; first [ tlia | split; [ tlia | exact I ] ] ].
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= clear_big; lia3.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.

(* submission 5's flag lemmas (P/MgU.P.F_fprintf.v, P/MgU.P.F_vfprintf_stdout.v) *)
Lemma land_mod_low_sn : forall f c k, 0 <= k -> 0 <= c < 2^k -> Z.land f c = Z.land (f mod 2^k) c.
Proof.
  intros f c k Hk Hc. rewrite <- (Z.land_ones f k) by lia. rewrite <- Z.land_assoc, (Z.land_comm (Z.ones k) c), Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma land_sub_mask_sn : forall u a b, Z.land a b = b -> Z.land u a = 0 -> Z.land u b = 0.
Proof. intros u a b Hab Hu. rewrite <- Hab, Z.land_assoc, Hu. apply Z.land_0_l. Qed.
Lemma mod_128_of_32_sn : forall a, (a mod 2^32) mod 128 = a mod 128.
Proof. intros a. change 128 with (2^7). rewrite <- !Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity. Qed.
Lemma sx32_mod128_sn : forall w : word, bv_unsigned (sx32 w) mod 128 = bv_unsigned w mod 128.
Proof.
  intros w. unfold sx32. rewrite unsigned_lit_wrap, swrap32_eq. pose proof (bv_unsigned_in_range 64 w) as R.
  unfold bv_modulus in R. change (2 ^ Z.of_N 64)%Z with 18446744073709551616%Z in R. change (2^64)%Z with 18446744073709551616%Z.
  rewrite <- (mod_128_of_32_sn (bv_unsigned w)). change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.
Lemma land_low7_sn : forall a c, 0 <= c < 128 -> Z.land a c = Z.land (a mod 128) c.
Proof. intros a c Hc. change 128 with (2^7). apply land_mod_low_sn; lia. Qed.
Lemma sflags_noerr_8_sn : forall (flags : word), Z.land (bv_unsigned flags) 40 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 8 = 0.
Proof.
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 8) with 8.
  rewrite land_low7_sn, sx32_mod128_sn, <- land_low7_sn by lia. eapply land_sub_mask_sn; [|exact H]. reflexivity.
Qed.
Lemma sflags_noerr_32_sn : forall (flags : word),
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 32 = 0.
Proof. intros flags. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 32) with 0. apply Z.land_0_r. Qed.
Lemma sflags_olderr0_sn : forall (flags : word), Z.land (bv_unsigned flags) 40 = 0 -> Z.land (bv_unsigned (sx32 flags)) 32 = 0.
Proof.
  intros flags H. rewrite land_low7_sn, sx32_mod128_sn, <- land_low7_sn by lia. eapply land_sub_mask_sn; [|exact H]. reflexivity.
Qed.
Lemma sflags_final_40_sn : forall (flags2 : word), Z.land (bv_unsigned flags2) 32 = 0 -> Z.land (bv_unsigned flags2) 8 = 0 ->
  Z.land (Z.lor (bv_unsigned (sx32 flags2)) 0) 40 = 0.
Proof.
  intros flags2 H32 H8. rewrite Z.lor_0_r. rewrite land_low7_sn, sx32_mod128_sn, <- land_low7_sn by lia.
  replace 40 with (Z.lor 32 8) by reflexivity. rewrite Z.land_lor_distr_r, H32, H8. reflexivity.
Qed.
(* the return value: [if (!f->wpos) ret = -1; if (f->flags & F_ERR) ret = -1;] as compiled (masks or-ed in) *)
Lemma ret_masks_sn : forall f b r, Z.land f 32 = 0 -> 0 < b ->
  Z_to_bv 64 (Z.lor (Z.land (bv_swrap 32 (Z.b2z (Z.land f 32 <? 1) + -1)) 18446744073709551615)
                    (Z.lor (Z.land (bv_swrap 32 (Z.b2z (0 <? b) + -1)) 18446744073709551615) (Z.land r 18446744073709551615)))
  = Z_to_bv 64 r.
Proof.
  intros f b r H Hb. rewrite H, (proj2 (Z.ltb_lt 0 b) Hb).
  replace (bv_swrap 32 (Z.b2z (0 <? 1) + -1)) with 0 by reflexivity.
  replace (bv_swrap 32 (Z.b2z true + -1)) with 0 by reflexivity.
  rewrite !Z.land_0_l, !Z.lor_0_l. apply ZBridge.Z_to_bv_land64.
Qed.

Lemma implM_ret_run : forall {A} (c : M (list Z) A) s Q ms a s',
  c s = ITree.Ret (Ok (a, s')) -> implM usegs c s Q ms -> evt usegs (Q a s') ms.
Proof. intros A c s Q ms a s' E H. unfold implM in H. rewrite E in H. exact H. Qed.

Section Sn.
  Variable FPP : Z -> Z -> Z -> Z -> Z -> option (list Z * Z).

  (** after vfprintf: the result [r] in a0; the FILE back to no buffer; the cookie and the destination as
      sn_write left them (k = min(n, |text|) bytes, then a NUL).  The FILE is at vfprintf's sp (vsnprintf's
      frame), the cookie right after it. *)
  Definition vfprintf_sn_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (Fp sbuf : Z) (rest72 : list byte) (out : list Z) (r D N : Z) (junkd : list byte) (lo : Z) (canary : word) (m : mem)
      : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem)
                      (flags' mode' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (Fp, Fp + 248); (D, D + N + 1)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ rw_cells usegs m' Fp
           (file_cells_ck 0 0 flags' 0 0 0 SN_WRITE sbuf 0 0 mode' 0xffffffff (Fp + 232) rest72)
      /\ Z.land (bv_unsigned flags') 40 = 0
      /\ rw_cells usegs m' (Fp + 232)
           [C8 (Z_to_bv 64 (D + Z.min N (zlength out))); C8 (Z_to_bv 64 (N - Z.min N (zlength out)))]
      /\ rw_cells usegs m' D [CB (Z.to_nat (Z.min N (zlength out))) (firstn (Z.to_nat (Z.min N (zlength out))) (zb out)); C1 (Z_to_bv 8 0);
                              CB (Z.to_nat (N - Z.min N (zlength out))) (skipn (S (Z.to_nat (Z.min N (zlength out)))) junkd)]
      /\ ssp_cells m' canary.

  Definition vfprintf_sn_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem)
           (A VA : Z) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
           (lo : Z) (canary : word)
           (Fp : Z) (flags mode : word) (wend e sbuf : Z) (rest72 : list byte) (D N : Z) (junkd : list byte),
      let q := bv_unsigned sp in
      Fp = q -> a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
      rw_cells usegs m Fp (file_cells_ck 0 0 flags wend e e SN_WRITE sbuf 0 0 mode 0xffffffff (Fp + 232) rest72) ->
      Z.land (bv_unsigned flags) 40 = 0 ->
      rw_cells usegs m (Fp + 232) [C8 (Z_to_bv 64 D); C8 (Z_to_bv 64 N)] ->
      rw_cells usegs m D [CB (Z.to_nat N + 1) junkd] ->
      bytes_at usegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      va_area m VA slots -> args_ok Fp (q - 352) 80 m lo q (q - VF_FRAME) slots args ->
      printf_pieces_f FPP fmt args = Some (ps, r) -> zlength (concat ps) <= SN_CAP ->
      Forall (fpcall_stmt Fp (q - 352) 80 (SINK_snf Fp (q - 352) (q - 368) (le8 (Z_to_bv 64 (Fp + 232)) ++ rest72))
                (TOPOK_sn (q - 368)) (OUTFP_snfp FPP))
             (fp_calls (length fmt) fmt args) ->
      stk usegs m lo q -> (lo <= q - VF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q + 248 < 2^63) ->
      ssp_cells m canary -> mem_inv usegs m -> frm0 fc ->
      (65536 <= A) -> fmt_ok A (zlength fmt) VA ->
      (q + 248 <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      (0 <= e < 2^63) -> (0 < sbuf < 2^63) ->
      (* the destination: below the stack, or above the cookie *)
      (0 <= N) -> (D + N + 1 <= 65536 \/ GLOBALS_TOP <= D) -> (D + N + 1 < 2^63) -> (D + N + 1 <= lo \/ q + 248 <= D) ->
      evt usegs (vfprintf_sn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F Fp sbuf rest72 (concat ps) r D N junkd lo canary m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_vfprintf)) fc None m (seg_rom usegs)).

  Theorem vfprintf_sn_proof : vfprintf_sn_stmt.
  Proof.
    unfold vfprintf_sn_stmt. intros until junkd. cbv zeta.
    intros EFp -> -> -> FC0 FL40 CK DST BY HF P1 VAA AOK PP CAP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI E0 SB0
      N0 D0 DHI SD.
    (* the destination's address is a byte address (it may lie below the image, so D0 does not give it) *)
    pose proof (bytes_at_bound _ _ _ _ (rw_cells_bytes_at' _ _ _ _ DST)) as DZ.
    assert (LR72 : length rest72 = 72%nat) by (destruct FC0 as [[W _] _]; cbn [cells_wf file_cells_ck cell_wf] in W; tauto).
    apply file_cells_cs_of_ck in FC0. rename FC0 into FC.
    set (tail0 := le8 (Z_to_bv 64 (Fp + 232)) ++ rest72) in *.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, fmt_ok in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length5 fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (Fp, Fp + 248); (D, D + N + 1)]%Z m) as MU. pose proof (wmono_refl usegs m) as WM.
    (* a second footprint, without the cookie and the destination, for the arguments' transport *)
    pose proof (munch_refl [(lo, bv_unsigned sp); (Fp, Fp + 232)]%Z m) as MU1.
    unfold file_cells_cs in FC.
    carve_frame 368%nat ST.
    apply (rw_cells_split_CB usegs _ _ [] 368 junk [] [8; 8; 248; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    do 12 zs. do 14 zs.

    pose proof printf_core1_proof as PC1. unfold printf_core1_stmt in PC1.
    eapply evt_cut.
    { eapply PC1; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, fmt_ok, zlength;
        [ exact BY | exact HF | exact P1 | reflexivity | exact ST | lia | lia | lia
        | unfold ssp_cells, got_ssp, ssp_guard; split; [exact SSP1 | exact SSP2] | assumption | lia | lia | lia ]. }
    cbv beta. intros ms' P. clear PC1. unfold printf_core1_post in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & STc & SSPc).
    rewrite !unsigned_lit in MUc, STc by lia.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSPc as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    zs. if_lit. zs. zs. if_lit. zs. zs. zs. zs. zs. zs. if_lit.
    do 10 zs.
    pose proof towrite_cs_proof as TW. unfold towrite_cs_stmt in TW.
    eapply evt_cut.
    { eapply TW; clear TW; rewrite ?unsigned_lit by lia; [ exact FC | | lia | lia | lia | assumption ].
      rewrite unsigned_lit; [apply sflags_noerr_8_sn; exact FL40|].
      pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
      unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
    cbv beta. intros ms' P. clear TW.
    destruct P as (x5' & x6' & x7' & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x28' & x29' & x30' & x31' & mode' & m'' & -> & MUc & WMc & MIt & FCt).
    rewrite !unsigned_lit in MUc, FCt by lia. clear FC.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m'' MUc WMc; clear MUc WMc; try clear MIc end.
    fix_ret.
    zs. if_lit. do 6 zs.
    set (B := bv_unsigned sp + -352) in *.

    match goal with H : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _ |- _ => rename H into FRv end.
    apply (rw_cells_split_CB usegs _ _ [_; _] 248 _ _ [80; 168]%nat) in FRv; [|reflexivity]. cbn [app mk_CB_cells] in FRv.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FRv. destruct FRv as [APC FRv]. cbn [cells_size csize Nat.add app] in FRv.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FRv. destruct FRv as [AP2 FRv]. cbn [cells_size csize Nat.add app] in FRv.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FRv. destruct FRv as [BUFc FRv]. cbn [cells_size csize Nat.add app] in FRv.
    replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8)%Z with B in BUFc by lia.
    replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 80)%Z with (bv_unsigned sp + -272)%Z in FRv by lia.
    replace (bv_unsigned sp + -368 + Z.of_nat 8)%Z with (bv_unsigned sp + -360)%Z in AP2 by lia.
    match type of BUFc with rw_cells _ _ _ [CB 80 ?b] => set (jb := b) in BUFc end. clearbody jb.
    match type of FRv with rw_cells _ _ _ (CB 168 ?b :: _) => set (jn := b) in FRv end. clearbody jn.
    pose proof (rw_CB_length _ _ _ _ BUFc) as LJB.
    replace (Z_to_bv 64 VA) with (Z_to_bv 64 (VA + 8 * 0)) in APC by (f_equal; lia).

    pose proof (printf_core_proof (list Z) Fp B 80 (SINK_snf Fp B (bv_unsigned sp + -368) tail0)
                  (TOPOK_sn (bv_unsigned sp + -368)) OUT_sn (OUTFP_snfp FPP)
                  (snf_sink_frame _ B _ tail0) (snf_sink_flags _ B _ tail0) (snf_topok _) (snf_out _ B _ tail0)) as PC2.
    unfold printf_core_stmt in PC2.
    assert (FR3 : 0 <= Z.land (bv_unsigned (sx32 flags)) 18446744073709551583 < 2^64).
    { pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
      unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
    eapply evt_cut.
    { eapply (implM_ret_run (printf_model OUT_sn (OUTFP_snfp FPP) fmt args) [] _ _ r (concat ps));
        [ apply printf_model_sn; [exact PP | exact CAP] | ].
      eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (args := args) (fmt := fmt);
        clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, fmt_ok, TOPOK_sn, zlength.
      all: try lia. all: try exact I.
      - unfold SINK_snf.
        exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode', jb.
        cbn [zb map app zlength length Z.of_nat]. rewrite Z.add_0_r.
        split; [exact FCt|]. rewrite unsigned_lit by lia.
        split; [apply sflags_noerr_32_sn|]. split; [apply sflags_noerr_8_sn; exact FL40|]. split; [exact BUFc|].
        unfold zlength, GLOBALS_TOP. rewrite LJB. subst B. rewrite EFp. cbn [length]. lia.
      - exact BY.
      - exact HF.
      - reflexivity.
      - exact APC.
      - exact VAA.
      - cbn [skipn Z.to_nat]. eapply args_ok_vf; [exact AOK | lia | exact MU1].
      - exact FPC.
      - exact STc.
      - split; [exact SSP1 | exact SSP2].
      - assumption.
      - exact FRM. }
    cbv beta. intros ms' P. clear PC2 MU1.
    unfold printf_core_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
    unfold SR in MUc. cbn [app] in MUc.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m3 MUc WMc; clear MUc WMc end.
    fix_ret.
    destruct SNK3 as (flags2 & mode2 & rest2 & FC3 & FL32' & FL8' & BUF3 & LEN3 & _).
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    unfold file_cells_cs in FC3.
    pose proof (rw_CB_length _ _ _ _ BUF3) as LB3.
    assert (CNT : bytes_at usegs m3 B (zb (concat ps))).
    { pose proof (rw_cells_bytes_at' _ _ _ _ BUF3) as BB. cbn [cells_bytes cbytes] in BB. rewrite app_nil_r in BB.
      apply bytes_at_app in BB. exact (proj1 BB). }
    (* mv s1,a0; andi s5,s5,32; beq s4,zero (the FILE's own buffer, nonzero) *)
    zs. zs. zs. if_cases Ks; zify_cond Ks; [exfalso; rewrite ?unsigned_lit in Ks by lia; lia|].
    (* f->write(f, 0, 0) = sn_write *)
    zs. zs. zs. zs. zs.
    eapply evt_cut.
    { eapply sn_flush_spec;
        [ apply file_cells_ck_of_cs; [exact LR72 | unfold file_cells_cs; exact FC3]
        | exact CNT | eassumption | eassumption | lia | lia | lia
        | rewrite ?unsigned_lit by lia; exact ST3
        | rewrite ?unsigned_lit by lia; lia | lia | rewrite ?unsigned_lit by lia; lia
        | assumption
        | rewrite ?unsigned_lit by lia; subst B; lia
        | unfold zlength in *; subst B; lia
        | lia | lia | lia ]. }
    cbv beta. intros ms' P. unfold sn_flush_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (z0 & z1 & z2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z3 & z4 & z5 & z6 & m4 & -> & MUc & WMc & MI4 & ST4 & FC4 & CK4 & DST4 & CNT4).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m4 MUc WMc; clear MUc WMc end.
    unfold file_cells_ck in FC4.
    fix_ret.
    (* the destination apart from the FILE, for the stores to come, cell by cell (one symbolic cell after another
       would give the store tactics a size they cannot read) *)
    assert (SDF : D + N + 1 <= Fp \/ Fp + 248 <= D) by lia.
    unfold zlength in DST4, CK4.
    set (kk := Z.min N (Z.of_nat (length (concat ps)))) in *.
    assert (KK : 0 <= kk <= N) by (subst kk; lia).
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in DST4. destruct DST4 as [DK DST4].
    cbn [cells_size csize Nat.add] in DST4. rewrite Nat.add_0_r in DST4.
    replace (D + Z.of_nat (Z.to_nat kk)) with (D + kk) in DST4 by lia.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in DST4. destruct DST4 as [DN DR].
    cbn [cells_size csize Nat.add] in DR. change (Z.of_nat 1) with 1 in DR.
    (* f->wpos is set: ret stays; buf, buf_size, wpos, wbase, wend restored; flags; no unlock; the canary *)
    do 9 zs.
    zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
    zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    do 9 zs.
    assert (F32 : Z.land (bv_unsigned (sx32 flags2)) 32 = 0)
      by (rewrite land_low7_sn, sx32_mod128_sn, <- land_low7_sn by lia; exact FL32').
    rewrite (ret_masks_sn _ B r F32) by (subst B; lia).
    (* release the frame: the two va_list slots, the 80-byte buffer, the rest *)
    lazymatch goal with A1 : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, A2 : rw_cells _ ?mm (bv_unsigned sp + -360)%Z _,
                        BU : rw_cells _ ?mm B [CB 80 ?bb], FR : rw_cells _ ?mm (bv_unsigned sp + -272)%Z ?rest |- _ =>
      assert (FALL : rw_cells usegs mm (bv_unsigned sp + -368) ([C8 apv] ++ [C8 (Z_to_bv 64 VA)] ++ [CB 80 bb] ++ rest));
      [ apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [exact A1|];
        apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact A2 | lia] |];
        apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact BU | subst B; lia] |];
        cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
      | clear A1 A2 BU FR ] end.
    cbn [app] in FALL.
    release_frame FALL ST4 (bv_unsigned sp).
    (* the destination's three pieces back into one *)
    lazymatch type of DK with rw_cells _ ?mm _ _ =>
      assert (DALL : rw_cells usegs mm D ([CB (Z.to_nat kk) (firstn (Z.to_nat kk) (zb (concat ps)))] ++
                                           C1 (Z_to_bv 8 0) :: [CB (Z.to_nat (N - kk)) (skipn (S (Z.to_nat kk)) junkd)])) end.
    { apply (proj2 (rw_cells_app usegs _ _ _ _)). split; [exact DK|].
      cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. replace (D + Z.of_nat (Z.to_nat kk)) with (D + kk) by lia.
      exact (rw_cells_cons1 _ _ _ _ DN DR). }
    cbn [app] in DALL. clear DK DN DR.
    apply evt_done. unfold vfprintf_sn_post. unfold zlength.
    do 17 eexists.
    lazymatch goal with FCf : rw_cells _ _ Fp (C4 (Z_to_bv 64 ?fl) :: _) |- _ =>
      exists (Z_to_bv 64 fl), mode2 end.
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [assumption|].
    split; [unfold file_cells_ck; eassumption|].
    split.
    { rewrite (sflags_olderr0_sn flags FL40). rewrite unsigned_lit; [apply sflags_final_40_sn; [exact FL32' | exact FL8']|].
      rewrite Z.lor_0_r. pose proof (bv_unsigned_in_range 64 (sx32 flags2)) as R4. unfold bv_modulus in R4.
      change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R4. lia. }
    split; [first [exact CK4 | eassumption]|]. split; [exact DALL|].
    split; [exact SSP1 | exact SSP2].
  Qed.
End Sn.
