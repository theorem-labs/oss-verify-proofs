(* gzio c3: musl's snprintf (gzio 0x28cb4): an 80-byte frame holding ra, s0, the canary, the va_list and the
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (inv3) *)
   five variadic registers a3..a7 (the va area at sp + 40), then vsnprintf(s, n, fmt, ap) (P/MgU.P.F_vsnprintf_sn.v),
   the canary, and vsnprintf's result.  Its post is vsnprintf's, at snprintf's registers. *)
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_vfprintf_sn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_vsnprintf_sn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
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

Section Snp.
  Variable FPP : Z -> Z -> Z -> Z -> Z -> option (list Z * Z).

  Definition SNP_DEPTH : Z := VSN_DEPTH + 80.

  (** snprintf(s, n, fmt, ...) with up to five arguments, all in a3..a7: vsnprintf's statement, the va_list
      replaced by the registers (the strings apart from snprintf's frame as from vsnprintf's). *)
  Definition snprintf_sn_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem)
           (Sd n A : Z) (jd : list byte) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z)
           (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      let qv := q - 80 - 304 in
      a0 = Z_to_bv 64 Sd -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A ->
      rw_cells usegs m Sd [CB (Z.to_nat n) jd] -> (1 <= n) -> (Sd + n <= 65536 \/ GLOBALS_TOP <= Sd) -> (Sd + n <= lo) ->
      bytes_at usegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      args_ok qv (qv - 352) 80 m lo q (qv - VF_FRAME) [a3; a4; a5; a6; a7] args ->
      args_off Sd [a3; a4; a5; a6; a7] args ->
      printf_pieces_f FPP fmt args = Some (ps, r) -> zlength (concat ps) <= SN_CAP ->
      Forall (fpcall_stmt qv (qv - 352) 80 (SINK_snf qv (qv - 352) (qv - 368) (le8 (Z_to_bv 64 (qv + 232)) ++ repeat (Z_to_bv 8 0) 72))
                (TOPOK_sn (qv - 368)) (OUTFP_snfp FPP))
             (fp_calls (length fmt) fmt args) ->
      stk usegs m lo q -> (lo <= q - SNP_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv usegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      evt usegs (vsnprintf_sn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (concat ps) r Sd n jd lo canary m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_snprintf)) fc None m (seg_rom usegs)).

  Theorem snprintf_sn_proof : snprintf_sn_stmt.
  Proof.
    unfold snprintf_sn_stmt. intros until canary. cbv zeta.
    intros -> -> -> DST N1 SG SLO BY HF P1 AOK AOFF PP CAP FPC ST LO GLO QHI SSP MI FRM HA0 HA.
    unfold SNP_DEPTH, VSN_DEPTH, VF_FRAME, VF_DEPTH, GLOBALS_TOP, STATIC_SPLIT in LO, GLO, SG, HA.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length5 fmt) as LZB. rewrite LZB in AB.
    unfold zlength in AB, HA.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (Sd, Sd + n)]%Z m) as MU. pose proof (wmono_refl usegs m) as WM.
    (* a second footprint, for the arguments' transport *)
    pose proof (munch_refl [(lo, bv_unsigned sp); (Sd, Sd + 1)]%Z m) as MU1.
    carve_frame 80%nat ST.
    apply (rw_cells_split_CB usegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
    cbn [mk_CB_cells app] in FR.
    (* the frame: ra, s0, a7, the canary's address, a3..a6, the canary, ap = sp + 40; a3 = sp + 40 *)
    do 15 zs.
    (* vsnprintf(s, n, fmt, sp + 40) *)
    zs.
    apply (proj1 (rw_cells_app usegs _ _ [_; _; _; _; _] _)) in FR. destruct FR as [FR0 VAc].
    cbn [cells_size csize Nat.add] in VAc.
    replace (bv_unsigned sp + -80 + Z.of_nat 40) with (bv_unsigned sp + -40) in VAc by lia.
    pose proof (vsnprintf_sn_proof FPP) as VSN. unfold vsnprintf_sn_stmt in VSN. cbv zeta in VSN.
    eapply evt_cut.
    { eapply VSN with (Sd := Sd) (n := n) (A := A) (VA := bv_unsigned sp + -40) (jd := jd) (fmt := fmt)
                      (slots := [a3; a4; a5; a6; a7]) (args := args) (ps := ps) (r := r) (lo := lo) (canary := canary);
        clear VSN; rewrite ?unsigned_lit by lia;
        unfold VSN_DEPTH, VF_FRAME, VF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, fmt_ok, zlength.
      all: try reflexivity. all: try lia.
      all: first [ exact DST | exact BY | exact HF | exact P1 | exact PP | exact CAP | exact AOFF
                 | exact FPC | exact ST | exact FRM | split; [exact SSP1 | exact SSP2]
                 | exact (rw_cells_bytes_at usegs _ _ _ VAc)
                 | eapply args_ok_vsn2; [exact AOK | exact AOFF | lia | lia | lia | exact MU1]
                 | cbn [length]; lia
                 | assumption ]. }
    cbv beta. intros ms' P. clear MU1.
    unfold vsnprintf_sn_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y0 & y1 & y2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y3 & y4 & y5 & y6 & Ft & fc' & m3
                   & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & DST3 & SSP3).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m3 MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    (* the canary *)
    zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    do 4 zs.
    (* release the frame *)
    lazymatch goal with F1 : rw_cells _ ?mm (bv_unsigned sp + -80) ?c1, V2 : rw_cells _ ?mm (bv_unsigned sp + -40) ?c2 |- _ =>
      assert (FALL : rw_cells usegs mm (bv_unsigned sp + -80) (c1 ++ c2));
      [ apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [exact F1|];
        cbn [cells_size csize Nat.add]; eapply rwc_eq; [exact V2 | lia]
      | clear F1 V2 ] end.
    cbn [app] in FALL.
    release_frame FALL ST3 (bv_unsigned sp).
    apply evt_done. unfold vsnprintf_sn_post.
    do 17 eexists.
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [assumption|].
    split; [exact DST3|].
    split; [exact SSP1 | exact SSP2].
  Qed.

  (** The two formats the gz layer passes: "%s" (gz_open's path) and "%s%s%s" (gz_error's message). *)
  Definition snp_fmt_s : list Z := [37; 115; 0].
  Definition snp_fmt_sss : list Z := [37; 115; 37; 115; 37; 115; 0].

  (* the model's tests on the strings' lengths, decided by the premises *)
  Local Ltac zl_decide :=
    repeat (first [ progress (change (zlength (@nil Z)) with 0)
                  | progress (rewrite ?orb_true_r)
                  | match goal with
                    | |- context [?a <? ?b] =>
                        first [ replace (a <? b) with false by (symmetry; apply Z.ltb_ge; unfold zlength in *; lia)
                              | replace (a <? b) with true by (symmetry; apply Z.ltb_lt; unfold zlength in *; lia) ]
                    | |- context [?a <=? ?b] =>
                        first [ replace (a <=? b) with false by (symmetry; apply Z.leb_gt; unfold zlength in *; lia)
                              | replace (a <=? b) with true by (symmetry; apply Z.leb_le; unfold zlength in *; lia) ]
                    end ]; cbn).

  Lemma pieces_s : forall s, zlength s < INT_MAX ->
    printf_pieces_f FPP snp_fmt_s [PA_s s] = Some ([[]; []; s], zlength s).
  Proof.
    intros s Hs. unfold printf_pieces_f, snp_fmt_s. cbn. change (zlength (@nil Z)) with 0. cbn.
    rewrite firstn_all2 by (unfold zlength in *; lia).
    unfold tail_pieces, pad_pieces. cbn. zl_decide.
    f_equal. f_equal. unfold zlength. lia.
  Qed.

  Lemma pieces_sss : forall s1 s2 s3, zlength s1 + zlength s2 + zlength s3 < INT_MAX ->
    printf_pieces_f FPP snp_fmt_sss [PA_s s1; PA_s s2; PA_s s3]
    = Some ([[]; []; s1; []; []; s2; []; []; s3], zlength s1 + zlength s2 + zlength s3).
  Proof.
    intros s1 s2 s3 Hs.
    assert (H1 : 0 <= zlength s1) by (unfold zlength; lia). assert (H2 : 0 <= zlength s2) by (unfold zlength; lia).
    assert (H3 : 0 <= zlength s3) by (unfold zlength; lia).
    unfold printf_pieces_f, snp_fmt_sss. cbn. change (zlength (@nil Z)) with 0. cbn.
    rewrite !firstn_all2 by (unfold zlength in *; lia).
    unfold tail_pieces, pad_pieces. cbn. zl_decide.
    f_equal. f_equal. unfold zlength in *. lia.
  Qed.

  Lemma fp_calls_s : forall s, fp_calls (length snp_fmt_s) snp_fmt_s [PA_s s] = [].
  Proof. intros s. reflexivity. Qed.
  Lemma fp_calls_sss : forall s1 s2 s3, fp_calls (length snp_fmt_sss) snp_fmt_sss [PA_s s1; PA_s s2; PA_s s3] = [].
  Proof. intros s1 s2 s3. reflexivity. Qed.

  Local Ltac snp_side :=
    first [ eassumption
          | apply pieces_s; unfold SN_CAP, INT_MAX in *; lia
          | apply pieces_sss; unfold SN_CAP, INT_MAX in *; lia
          | rewrite fp_calls_s; apply Forall_nil
          | rewrite fp_calls_sss; apply Forall_nil
          | cbn [concat app]; rewrite app_nil_r; unfold zlength in *; rewrite ?length_app; lia
          | repeat (apply Forall_cons; [cbv beta; lia|]); apply Forall_nil
          | repeat (split; [eassumption|]); exact I
          | unfold zlength, snp_fmt_s, snp_fmt_sss; cbn [length Z.of_nat]; lia
          | reflexivity ].

  (** snprintf(s, n, "%s", s1), the whole string fitting [SN_CAP]. *)
  Theorem snprintf_s_proof :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (Sd n A : Z) (jd : list byte) (str : list Z)
           (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      let qv := q - 80 - 304 in
      a0 = Z_to_bv 64 Sd -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A ->
      rw_cells usegs m Sd [CB (Z.to_nat n) jd] -> (1 <= n) -> (Sd + n <= 65536 \/ GLOBALS_TOP <= Sd) -> (Sd + n <= lo) ->
      bytes_at usegs m A (zb snp_fmt_s) ->
      arg_ok qv (qv - 352) 80 m lo q (qv - VF_FRAME) a3 (PA_s str) -> arg_off Sd a3 (PA_s str) ->
      zlength str <= SN_CAP ->
      stk usegs m lo q -> (lo <= q - SNP_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv usegs m -> frm0 fc ->
      (65536 <= A) -> (A + 3 <= STATIC_SPLIT) ->
      evt usegs (vsnprintf_sn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F str (zlength str) Sd n jd lo canary m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_snprintf)) fc None m (seg_rom usegs)).
  Proof.
    intros. pose proof snprintf_sn_proof as SNP. unfold snprintf_sn_stmt in SNP. cbv zeta in *.
    eapply evt_mono.
    { eapply (SNP ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m Sd n A jd snp_fmt_s [PA_s str] [[]; []; str] (zlength str) lo canary).
      all: snp_side. }
    intros ms' HP. cbn [concat app] in HP. rewrite app_nil_r in HP. exact HP.
  Qed.

  (** snprintf(s, n, "%s%s%s", s1, s2, s3), the whole text fitting [SN_CAP]. *)
  Theorem snprintf_sss_proof :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (Sd n A : Z) (jd : list byte) (str1 str2 str3 : list Z)
           (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      let qv := q - 80 - 304 in
      a0 = Z_to_bv 64 Sd -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A ->
      rw_cells usegs m Sd [CB (Z.to_nat n) jd] -> (1 <= n) -> (Sd + n <= 65536 \/ GLOBALS_TOP <= Sd) -> (Sd + n <= lo) ->
      bytes_at usegs m A (zb snp_fmt_sss) ->
      arg_ok qv (qv - 352) 80 m lo q (qv - VF_FRAME) a3 (PA_s str1) -> arg_off Sd a3 (PA_s str1) ->
      arg_ok qv (qv - 352) 80 m lo q (qv - VF_FRAME) a4 (PA_s str2) -> arg_off Sd a4 (PA_s str2) ->
      arg_ok qv (qv - 352) 80 m lo q (qv - VF_FRAME) a5 (PA_s str3) -> arg_off Sd a5 (PA_s str3) ->
      zlength str1 + zlength str2 + zlength str3 <= SN_CAP ->
      stk usegs m lo q -> (lo <= q - SNP_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv usegs m -> frm0 fc ->
      (65536 <= A) -> (A + 7 <= STATIC_SPLIT) ->
      evt usegs (vsnprintf_sn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (str1 ++ str2 ++ str3)
                   (zlength str1 + zlength str2 + zlength str3) Sd n jd lo canary m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_snprintf)) fc None m (seg_rom usegs)).
  Proof.
    intros. pose proof snprintf_sn_proof as SNP. unfold snprintf_sn_stmt in SNP. cbv zeta in *.
    eapply evt_mono.
    { eapply (SNP ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m Sd n A jd snp_fmt_sss [PA_s str1; PA_s str2; PA_s str3] [[]; []; str1; []; []; str2; []; []; str3]
                  (zlength str1 + zlength str2 + zlength str3) lo canary).
      all: snp_side. }
    intros ms' HP. cbn [concat app] in HP. rewrite app_nil_r in HP. exact HP.
  Qed.
End Snp.
