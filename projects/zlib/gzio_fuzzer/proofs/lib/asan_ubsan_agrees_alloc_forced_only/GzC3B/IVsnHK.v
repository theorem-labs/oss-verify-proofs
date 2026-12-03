(* SPDX-License-Identifier: MIT *)
                                                  
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import SysStep ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P Require Import Printf_sn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import FX_lib F_memset F_memcpy F_fwritex F_pop_arg F_printf_iface F_printf_core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import F_printf_snsink F_sn_write F_towrite F_vfprintf F_vsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import F_pkit R_m2s I_consts I_qck F_achk F_fpA_kit FX_Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_pcseg I_vprintfw I_vfsnw I_vsnw2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require F_printf_snfp F_ifrexpl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P Require F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3B Require Import IWalk IVsn PcomSil PcomOk ISnFmt ISnS IVsnH IVsnK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** printf's model of a vsnprintf call: the text of the format (given without its NUL) and the arguments is [out]
    (the form the theorems below take, for the bridge HGVS_A) *)
Definition vsn_modelA (fmt : list Z) (args : list parg) (out : list Z) : Prop :=
  printf_model OUT_sn OUTFP_sn (fmt ++ [0]) args [] = ITree.Ret (Ok (zlength out, out)).

Section WithRIP.
Hypothesis RIP : rip_stmt.

(* a side condition over the layout's constants and literal lengths *)
Local Ltac knum := unfold IVSN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd, SHADOW_LO, SHADOW_HI, fmt_ok in *;
  unfold zlength in *; cbn [length] in *; lia.

Theorem ivsn_dc_k : forall (t : Z) (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (usp D n A VA : Z) (dn : nat) (junkd : list byte) (lo : Z) (canary : word)
    (w : word) (ws : list word) (v r : Z) (o : list Z),
  (t = 100 \/ t = 99) ->
  rw_cells bsegs m D [CB dn junkd] ->
  bytes_at bsegs m A (zb [37; t; 0]) -> chkr m A 3 -> 65536 <= A -> A + 3 <= STATIC_SPLIT ->
  va_area m VA (w :: ws) -> -2^31 <= v < 2^31 -> bv_unsigned w mod 2^32 = v mod 2^32 ->
  printf_model OUT_sn OUTFP_sn [37; t; 0] [PA_i v] [] = ITree.Ret (Ok (r, o)) -> r = zlength o ->
  (Z.to_nat (Z.min (zlength o) (n - 1)) < dn)%nat -> zlength o + 1 < 2^31 -> 1 <= n < 2^31 ->
  stk bsegs m lo usp -> lo <= usp - IVSN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv bsegs m -> frm0 fc ->
  usp <= VA -> VA + 8 * zlength (w :: ws) < 2^63 ->
  dst_apart lo usp D dn -> (D + Z.of_nat dn <= VA \/ VA + 8 * zlength (w :: ws) <= D) -> D + Z.of_nat dn < 2^47 ->
  kHighShadowEnd + 8 <= lo -> ictx m -> (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt bsegs (ivsn_c_post_k ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd r o
               (Z.to_nat (Z.min (zlength o) (n - 1))) lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) (Z_to_bv 64 VA)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x473c0) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until o. intros Ht DST BY CKA A64 AS VAA Hv Hw MODEL HR ROOM RB Hn1 ST LO GLO SPH S16 SSP MI FRM QVA VAHI DA DVA DHI
    HS IC STKC ROD CHD RODF FRX PFC VSN.
  pose proof DA as (DA1 & DA2 & DA3).
  assert (PCX : pctx m) by (destruct IC as ((G2 & G1 & RM & SHC & RI) & _ & _ & M2S); split; [exact M2S| split; assumption]).
  assert (SEG : dlast_stmt [37; t]) by (destruct Ht as [-> | ->]; [exact dlast_d | exact dlast_c]).
  assert (CS : cstr_at m A (zb8 [37; t])).
  { split; [exact BY|].
    destruct Ht as [-> | ->]; intros [E|[E|[]]]; apply (f_equal (@bv_unsigned 8)) in E; unfold z8 in E; vm_compute in E;
      discriminate. }
  pose proof (chkr_chk_ok _ _ _ CKA) as CKA'.
  apply (ivsnprintf_c_k RIP) with (fmt := [37; t; 0]) (slots := w :: ws) (args := [PA_i v]) (F0 := lo) (B0 := lo) (BS0 := 0)
                              (ap0 := lo);
    first [ exact DST | exact BY | exact VAA | exact MODEL | exact HR | exact ROOM | exact RB | exact ST | exact SSP | exact MI
          | exact FRM | exact IC | exact STKC | exact ROD | exact CHD | exact RODF | exact FRX | exact PFC | exact VSN | exact CKA
          | exact QVA | exact VAHI | exact DVA | exact DA1 | exact DA2 | exact DA3 | exact DHI | exact HS | exact A64
          | (destruct Ht as [-> | ->]; reflexivity)
          | (lazymatch goal with |- Forall _ _ => destruct Ht as [-> | ->]; repeat constructor; lia end)
          | (lazymatch goal with |- forall _, munch _ _ _ -> args_ok _ _ _ _ _ _ _ _ _ =>
               intros m' _; cbn [args_ok arg_ok]; split; [split; [exact Hv | exact Hw] | destruct ws; exact I] end)
          | (lazymatch goal with |- vsn_fp_ok _ _ => unfold vsn_fp_ok; intros; destruct Ht as [-> | ->]; cbn; constructor end)
          | (apply (pcom_v_dlast RIP lo A VA usp m [37; t]);
               first [exact SEG | reflexivity | exact CS | exact CKA' | exact PCX | assumption | knum])
          | (apply (vf_v_dlast RIP lo A VA usp D dn m [37; t]);
               first [exact SEG | reflexivity | exact CS | exact CKA' | exact PCX | exact DA | assumption | knum])
          | knum ].
Qed.

(** "%f" of a promoted double in the first va slot *)
Theorem ivsn_f_k : forall (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (usp D n A VA : Z) (dn : nat) (junkd : list byte) (lo : Z) (canary : word)
    (w : word) (ws : list word) (d r : Z) (o : list Z),
  rw_cells bsegs m D [CB dn junkd] ->
  bytes_at bsegs m A (zb [37; 102; 0]) -> chkr m A 3 -> 65536 <= A -> A + 3 <= STATIC_SPLIT ->
  va_area m VA (w :: ws) -> PSF.promoted_double d -> bv_unsigned w = d ->
  printf_model OUT_sn OUTFP_sn [37; 102; 0] [PA_g d] [] = ITree.Ret (Ok (r, o)) -> r = zlength o ->
  (Z.to_nat (Z.min (zlength o) (n - 1)) < dn)%nat -> zlength o + 1 < 2^31 -> 1 <= n < 2^31 ->
  stk bsegs m lo usp -> lo <= usp - IVSN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv bsegs m -> frm0 fc ->
  usp <= VA -> VA + 8 * zlength (w :: ws) < 2^63 ->
  dst_apart lo usp D dn -> (D + Z.of_nat dn <= VA \/ VA + 8 * zlength (w :: ws) <= D) -> D + Z.of_nat dn < 2^47 ->
  kHighShadowEnd + 8 <= lo -> ictx m -> (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt bsegs (ivsn_c_post_k ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd r o
               (Z.to_nat (Z.min (zlength o) (n - 1))) lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) (Z_to_bv 64 VA)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x473c0) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until o. intros DST BY CKA A64 AS VAA PD Hw MODEL HR ROOM RB Hn1 ST LO GLO SPH S16 SSP MI FRM QVA VAHI DA DVA DHI
    HS IC STKC ROD CHD RODF FRX PFC VSN.
  pose proof DA as (DA1 & DA2 & DA3).
  assert (PCX : pctx m) by (destruct IC as ((G2 & G1 & RM & SHC & RI) & _ & _ & M2S); split; [exact M2S| split; assumption]).
  assert (CS : cstr_at m A (zb8 [37; 102])).
  { split; [exact BY|].
    intros [E|[E|[]]]; apply (f_equal (@bv_unsigned 8)) in E; unfold z8 in E; vm_compute in E; discriminate. }
  pose proof (chkr_chk_ok _ _ _ CKA) as CKA'.
  destruct (ASF.printf_f_model d PD) as (r' & o' & _ & _ & _ & _ & FPCS).
  apply (ivsnprintf_c_k RIP) with (fmt := [37; 102; 0]) (slots := w :: ws) (args := [PA_g d]) (F0 := lo) (B0 := lo) (BS0 := 0)
                              (ap0 := lo);
    first [ exact DST | exact BY | exact VAA | exact MODEL | exact HR | exact ROOM | exact RB | exact ST | exact SSP | exact MI
          | exact FRM | exact IC | exact STKC | exact ROD | exact CHD | exact RODF | exact FRX | exact PFC | exact VSN | exact CKA
          | exact QVA | exact VAHI | exact DVA | exact DA1 | exact DA2 | exact DA3 | exact DHI | exact HS | exact A64
          | reflexivity
          | (lazymatch goal with |- Forall _ _ => repeat constructor; lia end)
          | (lazymatch goal with |- forall _, munch _ _ _ -> args_ok _ _ _ _ _ _ _ _ _ =>
               intros m' _; cbn [args_ok arg_ok]; split; [exact Hw | destruct ws; exact I] end)
          | (lazymatch goal with |- vsn_fp_ok _ _ =>
               unfold vsn_fp_ok; intros Fp B TOP fl0 j1 j2 lbfw frest me ROD' FRX';
               eapply Forall_impl; [| exact FPCS]; intros c Hc;
               exact (ASF.sn_fpcall RIP (AIX.ifrexpl_proof RIP) Fp fl0 j1 j2 lbfw frest B TOP me c ROD' FRX' Hc) end)
          | (apply (pcom_v_dlast RIP lo A VA usp m [37; 102]);
               first [exact dlast_f | reflexivity | exact CS | exact CKA' | exact PCX | assumption | knum])
          | (apply (vf_v_dlast RIP lo A VA usp D dn m [37; 102]);
               first [exact dlast_f | reflexivity | exact CS | exact CKA' | exact PCX | exact DA | assumption | knum])
          | knum ].
Qed.

(** "%s" of the C string the first va slot points to, at or above the va area *)
Theorem ivsn_s_k : forall (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (usp D n A VA : Z) (dn : nat) (junkd : list byte) (lo : Z) (canary : word)
    (w : word) (ws : list word) (s : list Z) (slack : list byte) (r : Z) (o : list Z),
  rw_cells bsegs m D [CB dn junkd] ->
  bytes_at bsegs m A (zb [37; 115; 0]) -> chkr m A 3 -> 65536 <= A -> A + 3 <= STATIC_SPLIT ->
  va_area m VA (w :: ws) -> sarg m lo usp (bv_unsigned w) s slack -> VA <= bv_unsigned w ->
  (bv_unsigned w + zlength s + 1 + zlength slack <= D \/ D + Z.of_nat dn <= bv_unsigned w) ->
  printf_model OUT_sn OUTFP_sn [37; 115; 0] [PA_s s] [] = ITree.Ret (Ok (r, o)) -> r = zlength o ->
  (Z.to_nat (Z.min (zlength o) (n - 1)) < dn)%nat -> zlength o + 1 < 2^31 -> 1 <= n < 2^31 ->
  stk bsegs m lo usp -> lo <= usp - IVSN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv bsegs m -> frm0 fc ->
  usp <= VA -> VA + 8 * zlength (w :: ws) < 2^63 ->
  dst_apart lo usp D dn -> (D + Z.of_nat dn <= VA \/ VA + 8 * zlength (w :: ws) <= D) -> D + Z.of_nat dn < 2^47 ->
  kHighShadowEnd + 8 <= lo -> ictx m -> (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt bsegs (ivsn_c_post_k ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd r o
               (Z.to_nat (Z.min (zlength o) (n - 1))) lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) (Z_to_bv 64 VA)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x473c0) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until o. intros DST BY CKA A64 AS VAA SA VS SD MODEL HR ROOM RB Hn1 ST LO GLO SPH S16 SSP MI FRM QVA VAHI DA DVA DHI
    HS IC STKC ROD CHD RODF FRX PFC VSN.
  pose proof DA as (DA1 & DA2 & DA3).
  assert (PCX : pctx m) by (destruct IC as ((G2 & G1 & RM & SHC & RI) & _ & _ & M2S); split; [exact M2S| split; assumption]).
  assert (CS : cstr_at m A (zb8 [37; 115])).
  { split; [exact BY|].
    intros [E|[E|[]]]; apply (f_equal (@bv_unsigned 8)) in E; unfold z8 in E; vm_compute in E; discriminate. }
  pose proof (chkr_chk_ok _ _ _ CKA) as CKA'.
  pose proof (sarg_str_ok _ _ _ _ _ _ SA) as SOK.
  assert (SL : ro_cells bsegs m VA [C8 (Z_to_bv 64 (bv_unsigned w))])
    by (rewrite Z_to_bv_bv_unsigned; exact (va_slot0 _ _ _ _ VAA)).
  pose proof (zlength_nonneg s). pose proof (zlength_nonneg slack).
  assert (LZ : Z.of_nat (length (zb s)) = zlength s) by (unfold zb, zlength; rewrite length_map; reflexivity).
  apply (ivsnprintf_c_k RIP) with (fmt := [37; 115; 0]) (slots := w :: ws) (args := [PA_s s]) (F0 := lo) (B0 := lo) (BS0 := 0)
                              (ap0 := lo);
    first [ exact DST | exact BY | exact VAA | exact MODEL | exact HR | exact ROOM | exact RB | exact ST | exact SSP | exact MI
          | exact FRM | exact IC | exact STKC | exact ROD | exact CHD | exact RODF | exact FRX | exact PFC | exact VSN | exact CKA
          | exact QVA | exact VAHI | exact DVA | exact DA1 | exact DA2 | exact DA3 | exact DHI | exact HS | exact A64
          | reflexivity
          | (lazymatch goal with |- Forall _ _ => repeat constructor; lia end)
          | (lazymatch goal with |- forall _, munch _ _ _ -> args_ok _ _ _ _ _ _ _ _ _ =>
               intros m' MU'; apply (sarg_arg_ok_v m m' lo usp D dn w ws s slack);
               first [exact SA | exact MU' | exact SD | exact DA3 | knum] end)
          | (lazymatch goal with |- vsn_fp_ok _ _ => unfold vsn_fp_ok; intros; cbn; constructor end)
          | (apply (pcom_v_s RIP lo A VA usp m (bv_unsigned w) (zb s));
               first [exact CS | exact CKA' | exact PCX | exact SL | exact SOK | assumption | knum])
          | (apply (vf_v_s RIP lo A VA usp D dn m (bv_unsigned w) (zb s) (zlength (w :: ws)));
               first [exact CS | exact CKA' | exact PCX | exact SL | exact SOK | exact DA | exact DVA | exact VS
                     | (rewrite LZ; destruct SD; [left | right]; lia) | assumption | knum])
          | knum ].
Qed.

(** a text with no '%' (possibly empty), static or at or above the va area, and no arguments *)
Theorem ivsn_t_k : forall (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (usp D n A VA : Z) (dn : nat) (junkd : list byte) (lo : Z) (canary : word)
    (slots : list word) (l : list Z) (r : Z) (o : list Z),
  rw_cells bsegs m D [CB dn junkd] ->
  bytes_at bsegs m A (zb (l ++ [0])) -> Forall (fun c => 0 < c < 256 /\ c <> 37) l -> chkr m A (zlength l + 1) ->
  65536 <= A -> (A + zlength l + 1 <= STATIC_SPLIT \/ VA <= A) -> A + zlength l + 1 <= 2^47 ->
  (D + Z.of_nat dn <= A \/ A + zlength l + 1 <= D) -> zlength l <= INT_MAX ->
  va_area m VA slots ->
  printf_model OUT_sn OUTFP_sn (l ++ [0]) [] [] = ITree.Ret (Ok (r, o)) -> r = zlength o ->
  (Z.to_nat (Z.min (zlength o) (n - 1)) < dn)%nat -> zlength o + 1 < 2^31 -> 1 <= n < 2^31 ->
  stk bsegs m lo usp -> lo <= usp - IVSN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv bsegs m -> frm0 fc ->
  usp <= VA -> VA + 8 * zlength slots < 2^63 ->
  dst_apart lo usp D dn -> (D + Z.of_nat dn <= VA \/ VA + 8 * zlength slots <= D) -> D + Z.of_nat dn < 2^47 ->
  kHighShadowEnd + 8 <= lo -> ictx m -> (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt bsegs (ivsn_c_post_k ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd r o
               (Z.to_nat (Z.min (zlength o) (n - 1))) lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) (Z_to_bv 64 VA)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x473c0) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until o. intros DST BY TX CKA A64 AS AH DAF LI VAA MODEL HR ROOM RB Hn1 ST LO GLO SPH S16 SSP MI FRM QVA VAHI DA DVA
    DHI HS IC STKC ROD CHD RODF FRX PFC VSN.
  pose proof DA as (DA1 & DA2 & DA3).
  assert (PCX : pctx m) by (destruct IC as ((G2 & G1 & RM & SHC & RI) & _ & _ & M2S); split; [exact M2S| split; assumption]).
  pose proof (chkr_chk_ok _ _ _ CKA) as CKA'.
  pose proof (zlength_nonneg l) as L0.
  assert (NP : Forall (fun c => c <> 37) l) by (eapply Forall_impl; [| exact TX]; intros c [_ H]; exact H).
  assert (NZ : Forall (fun c => 0 < c < 256) l) by (eapply Forall_impl; [| exact TX]; intros c [H _]; exact H).
  assert (ZL : zlength (l ++ [0]) = zlength l + 1) by (rewrite zlength_app; reflexivity).
  apply (ivsnprintf_c_k RIP) with (fmt := l ++ [0]) (slots := slots) (args := []) (F0 := lo) (B0 := lo) (BS0 := 0) (ap0 := lo);
    first [ exact DST | exact BY | exact VAA | exact MODEL | exact HR | exact ROOM | exact RB | exact ST | exact SSP | exact MI
          | exact FRM | exact IC | exact STKC | exact ROD | exact CHD | exact RODF | exact FRX | exact PFC | exact VSN
          | exact QVA | exact VAHI | exact DVA | exact DA1 | exact DA2 | exact DA3 | exact DHI | exact HS | exact A64
          | (rewrite ZL; exact CKA)
          | (rewrite ZL; exact DAF)
          | exact (pass1_ok_text l NP LI)
          | (lazymatch goal with |- Forall _ _ =>
               apply Forall_forall; intros c Hc; apply in_app_or in Hc;
               destruct Hc as [Hc|[<-|[]]]; [rewrite Forall_forall in NZ; specialize (NZ c Hc); lia | lia] end)
          | (lazymatch goal with |- forall _, munch _ _ _ -> args_ok _ _ _ _ _ _ _ _ _ =>
               intros m' _; destruct slots; exact I end)
          | (lazymatch goal with |- vsn_fp_ok _ _ => unfold vsn_fp_ok; intros; rewrite fp_calls_nil; constructor end)
          | (lazymatch goal with |- fmt_ok _ _ _ =>
               unfold fmt_ok; rewrite ZL; unfold STATIC_SPLIT in AS; destruct AS; [left | right]; lia end)
          | (lazymatch goal with |- pcom_ok _ _ _ _ _ _ =>
               destruct l as [|c0 rest];
               [ apply (pcom_v_empty RIP lo A VA usp m);
                   first [exact BY | exact CKA' | exact PCX | assumption | (destruct AS; [left | right]; knum) | knum]
               | assert (CS : cstr_at m A (zb8 (c0 :: rest)))
                   by (split; [unfold zb in BY; rewrite map_app in BY; exact BY | exact (zb_nz _ NZ)]);
                 apply (pcom_v_txt RIP lo A VA usp m (c0 :: rest));
                   first [ exact (txt_ok_of _ TX) | exact CS | exact PCX | (cbn [length]; lia)
                         | (unfold zlength in *; exact CKA') | assumption
                         | (destruct AS; [left | right]; knum) | knum ] ] end)
          | (lazymatch goal with |- vf_silent _ _ _ _ _ _ _ =>
               destruct l as [|c0 rest];
               [ apply (vf_v_empty RIP lo A VA usp D dn m);
                   first [exact BY | exact CKA' | exact PCX | exact DA | assumption
                         | (destruct AS; [left | right]; knum) | knum]
               | assert (CS : cstr_at m A (zb8 (c0 :: rest)))
                   by (split; [unfold zb in BY; rewrite map_app in BY; exact BY | exact (zb_nz _ NZ)]);
                 apply (vf_v_txt RIP lo A VA usp D dn m (c0 :: rest));
                   first [ exact (txt_ok_of _ TX) | exact CS | exact PCX | exact DA | (cbn [length]; lia)
                         | (unfold zlength in *; exact CKA') | (unfold zlength in *; exact DAF) | assumption
                         | (destruct AS; [left | right]; knum) | knum ] ] end)
          | assumption
          | knum ].
Qed.

End WithRIP.
