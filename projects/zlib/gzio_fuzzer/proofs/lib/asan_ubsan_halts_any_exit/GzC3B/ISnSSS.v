(* SPDX-License-Identifier: MIT *)
(* gz_error's snprintf(q, n, "%s%s%s", s1, s2, s3) through the ASan interceptor, text kept, in
   GzFPA's world: printf's model of "%s%s%s" (the text is the three strings), the three strings as printf_core's
   arguments, and isnp_sss, ISn.isnprintf_c at that format from the strings' facts at the entry memory. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import SysStep ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.P Require Import Printf_sn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import FX_lib F_memset F_memcpy F_fwritex F_pop_arg F_printf_iface F_printf_core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import F_printf_snsink F_sn_write F_towrite F_vfprintf F_vsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import F_pkit R_m2s I_consts I_qck F_achk F_fpA_kit FX_Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_vprintfw I_vfsnw I_vsnw2 I_snpw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3B Require Import IWalk IVsn PcomOk ISnWalk ISn ISnFmt ISnS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition dir_s : dir := {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 115; d_ty := T_PTR |}.

(** one "%s" step of printf's pieces loop (the directive followed by at least one more code: the next directive or
    the NUL; parse_dir looks at the code after the conversion) *)
Lemma loop_s : forall fuel c rest s args cnt, 0 <= cnt -> zlength s < INT_MAX - cnt ->
  printf_pieces_loop (S fuel) (37 :: 115 :: c :: rest) (PA_s s :: args) cnt =
  match printf_pieces_loop fuel (c :: rest) args (cnt + zlength s) with
  | Some (ps, r) => Some ([] :: [[]; s] ++ ps, r)
  | None => None
  end.
Proof.
  intros fuel c rest s args cnt Hc Hs.
  change (printf_pieces_loop (S fuel) (37 :: 115 :: c :: rest) (PA_s s :: args) cnt) with
    (let? (ps1, cnt') := conv_pieces cnt dir_s (PA_s s) in
     let? (ps, r) := printf_pieces_loop fuel (c :: rest) args cnt' in Some ([] :: ps1 ++ ps, r)).
  unfold dir_s. rewrite (conv_pieces_s_at cnt s Hc Hs). reflexivity.
Qed.

Lemma pieces_sss : forall s1 s2 s3, zlength s1 + zlength s2 + zlength s3 <= 80 ->
  printf_pieces [37; 115; 37; 115; 37; 115; 0] [PA_s s1; PA_s s2; PA_s s3]
  = Some ([[]; []; s1; []; []; s2; []; []; s3], zlength s1 + zlength s2 + zlength s3).
Proof.
  intros s1 s2 s3 H. pose proof (zlength_nonneg s1). pose proof (zlength_nonneg s2). pose proof (zlength_nonneg s3).
  unfold printf_pieces. cbn [Datatypes.length].
  rewrite (loop_s 6 _ _ s1 _ 0) by (unfold INT_MAX; lia).
  rewrite (loop_s 5 _ _ s2 _ (0 + zlength s1)) by (unfold INT_MAX; lia).
  rewrite (loop_s 4 _ _ s3 _ (0 + zlength s1 + zlength s2)) by (unfold INT_MAX; lia).
  cbn. repeat f_equal. all: lia.
Qed.

Lemma model_sss : forall s1 s2 s3, zlength s1 + zlength s2 + zlength s3 <= 80 ->
  printf_model OUT_sn OUTFP_sn [37; 115; 37; 115; 37; 115; 0] [PA_s s1; PA_s s2; PA_s s3] []
  = ITree.Ret (Ok (zlength s1 + zlength s2 + zlength s3, s1 ++ s2 ++ s3)).
Proof.
  intros s1 s2 s3 H.
  rewrite (printf_model_sn _ _ [[]; []; s1; []; []; s2; []; []; s3] (zlength s1 + zlength s2 + zlength s3)).
  - cbn [concat app]. rewrite !app_nil_r. reflexivity.
  - exact (pieces_sss s1 s2 s3 H).
  - cbn [concat app]. rewrite !app_nil_r. rewrite !zlength_app.
    unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A.F_printf_iface.SN_CAP,
      OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.P.F_printf_iface.SN_CAP. lia.
Qed.

(** one string slot, after the interceptor's writes *)
Lemma sarg_arg1 : forall m m' lo usp D dn S s slack,
  sarg m lo usp S s slack -> munch [(lo, usp); (D, D + Z.of_nat dn)] m m' ->
  (S + zlength s + 1 + zlength slack <= D \/ D + Z.of_nat dn <= S) -> (D + Z.of_nat dn <= SHADOW_LO \/ SHADOW_HI <= D) ->
  kHighShadowEnd + 8 <= lo -> lo + 232 <= usp ->
  arg_ok lo lo 0 m' lo usp lo (Z_to_bv 64 S) (PA_s s).
Proof.
  intros m m' lo usp D dn S s slack SA MU SD DSH HS LU.
  pose proof (sarg_arg_ok m m' lo usp D dn S s slack (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                SA MU SD DSH HS LU) as H.
  cbn [args_ok] in H. exact (proj1 H).
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

(* a side condition over the layout's constants and literal lengths *)
Local Ltac knum := unfold ISN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd, SHADOW_LO, SHADOW_HI in *;
  unfold zlength in *; cbn [length] in *; lia.

(** gz_error's snprintf(D, n, "%s%s%s", S1, S2, S3): the interceptor's whole call, the text kept *)
Theorem isnp_sss : forall (ra gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (usp D n A : Z) (dn : nat) (junkd : list byte) (lo : Z) (canary : word)
    (S1 S2 S3 : Z) (x1 x2 x3 : list Z) (sl1 sl2 sl3 : list byte),
  rw_cells bsegs m D [CB dn junkd] ->
  bytes_at bsegs m A (zb [37; 115; 37; 115; 37; 115; 0]) -> chkr m A 7 -> 65536 <= A -> A + 7 <= STATIC_SPLIT ->
  sarg m lo usp S1 x1 sl1 -> (S1 + zlength x1 + 1 + zlength sl1 <= D \/ D + Z.of_nat dn <= S1) ->
  sarg m lo usp S2 x2 sl2 -> (S2 + zlength x2 + 1 + zlength sl2 <= D \/ D + Z.of_nat dn <= S2) ->
  sarg m lo usp S3 x3 sl3 -> (S3 + zlength x3 + 1 + zlength sl3 <= D \/ D + Z.of_nat dn <= S3) ->
  zlength x1 + zlength x2 + zlength x3 <= 80 -> (length (x1 ++ x2 ++ x3) < dn)%nat ->
  zlength x1 + zlength x2 + zlength x3 <= n - 1 -> 1 <= n < 2^31 ->
  stk bsegs m lo usp -> lo <= usp - ISN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv bsegs m -> frm0 fc ->
  dst_apart lo usp D dn -> D + Z.of_nat dn < 2^47 -> kHighShadowEnd + 8 <= lo -> ictx m ->
  (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt bsegs (isn_c_post ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd
               (zlength x1 + zlength x2 + zlength x3) (x1 ++ x2 ++ x3) lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A)
             (Z_to_bv 64 S1) (Z_to_bv 64 S2) (Z_to_bv 64 S3) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x473c8) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until sl3. intros DST BY CKA A64 AS SA1 SD1 SA2 SD2 SA3 SD3 SL ROOM Hn Hn1 ST LO GLO SPH S16 SSP MI FRM DA DHI HS
    IC STKC ROD CHD RODF FRX PFC VSN.
  pose proof DA as (DA1 & DA2 & DA3).
  pose proof (sarg_str_ok _ _ _ _ _ _ SA1) as SOK1. pose proof (sarg_str_ok _ _ _ _ _ _ SA2) as SOK2.
  pose proof (sarg_str_ok _ _ _ _ _ _ SA3) as SOK3.
  assert (PCX : pctx m) by (destruct IC as ((G2 & G1 & RM & SHC & RI) & _ & _ & M2S); split; [exact M2S| split; assumption]).
  assert (CS : cstr_at m A (zb8 [37; 115; 37; 115; 37; 115])).
  { split; [exact BY|].
    intros [E|[E|[E|[E|[E|[E|[]]]]]]]; apply (f_equal (@bv_unsigned 8)) in E; unfold z8 in E; vm_compute in E; discriminate. }
  pose proof (chkr_chk_ok _ _ _ CKA) as CKA'.
  pose proof (zlength_nonneg x1). pose proof (zlength_nonneg x2). pose proof (zlength_nonneg x3).
  pose proof (zlength_nonneg sl1). pose proof (zlength_nonneg sl2). pose proof (zlength_nonneg sl3).
  assert (LZ : forall x, Z.of_nat (length (zb x)) = zlength x) by (intros x; unfold zb, zlength; rewrite length_map; reflexivity).
  assert (LZ3 : zlength (x1 ++ x2 ++ x3) = zlength x1 + zlength x2 + zlength x3) by (rewrite !zlength_app; lia).
  apply (isnprintf_c RIP) with (fmt := [37; 115; 37; 115; 37; 115; 0]) (args := [PA_s x1; PA_s x2; PA_s x3])
                               (F0 := lo) (B0 := lo) (BS0 := 0) (ap0 := lo);
    first [ exact DST | exact BY | exact ST | exact SSP | exact MI | exact FRM | exact IC | exact STKC | exact ROD | exact CHD
          | exact RODF | exact FRX | exact PFC | exact VSN | exact DA1 | exact DA2 | exact DA3 | exact CKA | exact ROOM
          | (symmetry; exact LZ3) | reflexivity
          | (lazymatch goal with |- Forall _ _ => repeat constructor; lia end)
          | (lazymatch goal with |- forall _, munch _ _ _ -> args_ok _ _ _ _ _ _ _ _ _ =>
               intros m' MU'; cbn [args_ok]; split; [| split; [| split; [| exact I]]];
               first [ apply (sarg_arg1 m m' lo usp D dn S1 x1 sl1); first [exact SA1 | exact MU' | exact SD1 | exact DA3 | knum]
                     | apply (sarg_arg1 m m' lo usp D dn S2 x2 sl2); first [exact SA2 | exact MU' | exact SD2 | exact DA3 | knum]
                     | apply (sarg_arg1 m m' lo usp D dn S3 x3 sl3); first [exact SA3 | exact MU' | exact SD3 | exact DA3 | knum] ]
             end)
          | exact (model_sss x1 x2 x3 SL)
          | (lazymatch goal with |- vsn_fp_ok _ _ => unfold vsn_fp_ok; intros; cbn; constructor end)
          | (apply (pcom_ok_sn_sss RIP lo A usp a6 a7 m S1 S2 S3 (zb x1) (zb x2) (zb x3));
             first [exact CS | exact CKA' | exact PCX | exact SOK1 | exact SOK2 | exact SOK3 | knum])
          | (apply (vf_silent_sn_sss RIP lo A usp D dn a6 a7 m S1 S2 S3 (zb x1) (zb x2) (zb x3));
             first [exact CS | exact CKA' | exact PCX | exact SOK1 | exact SOK2 | exact SOK3 | exact DA
                   | (rewrite LZ; destruct SD1; [left | right]; lia)
                   | (rewrite LZ; destruct SD2; [left | right]; lia)
                   | (rewrite LZ; destruct SD3; [left | right]; lia)
                   | knum])
          | (rewrite LZ3; knum)
          | knum ].
Qed.
End WithRIP.
