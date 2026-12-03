(* SPDX-License-Identifier: MIT *)
(* gzvprintf's vsnprintf call on gzio's ASan image at the harness's five gzprintf formats, in
   GzFPA's world.  IVsn.ivsnprintf_c with its two printf_common silence premises (the interceptor's own call, pcom_ok,
   and the vfprintf interceptor's inside REAL vsnprintf, vf_silent), the arguments (args_ok) and the "%f" fmt_fp calls
   (vsn_fp_ok) discharged for "%d" and "%c" of an int, "%f" of a promoted double, "%s" of a C string, and a text with
   no '%' (possibly empty, possibly on the caller's stack).  printf's model of the call is a premise: the bridge
   takes it from HGVS_A. *)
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_pcseg I_vprintfw I_vfsnw I_vsnw2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require F_printf_snfp F_ifrexpl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.P Require F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3B Require Import IWalk IVsn PcomSil PcomOk ISnFmt ISnS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Module ASF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A.F_printf_snfp.
Module PSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.P.F_printf_snfp.
Module AIX := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A.F_ifrexpl.

(* ------------------------------------------------------------------------- *)
(* Facts of the format, the arguments and printf's first pass                 *)
(* ------------------------------------------------------------------------- *)

(** a text has no fmt_fp call *)
Lemma fp_calls_nil : forall fuel s, fp_calls fuel s [] = [].
Proof.
  induction fuel as [|fuel IH]; intros s; [reflexivity|]. cbn [fp_calls].
  destruct s as [|c s']; [reflexivity|]. destruct (c =? 0); [reflexivity|].
  destruct (0 <? zlength (lit_run (c :: s'))); [apply IH|].
  destruct (skipn _ _) as [|c1 s2]; [reflexivity|]. destruct (parse_dir s2) as [[d s3]|]; reflexivity.
Qed.

Lemma lit_run_len : forall l, Forall (fun c => c <> 37) l -> (length (lit_run (l ++ [0%Z])) <= length l)%nat
  /\ exists r, skipn (length (lit_run (l ++ [0%Z]))) (l ++ [0]) = 0 :: r.
Proof.
  induction l as [|a l IH]; intros H; [split; [cbn; lia | exists []; reflexivity]|].
  inversion H as [|a' l' Ha Hl]; subst. cbn [app lit_run]. rewrite (proj2 (Z.eqb_neq a 37) Ha), orb_false_r.
  destruct (Z.eqb_spec a 0) as [A0|A0].
  - subst a. split; [cbn; lia | exists (l ++ [0]); reflexivity].
  - destruct (IH Hl) as [L [r E]]. split; [cbn [length]; lia | exists r; exact E].
Qed.

(** printf's first pass accepts a format with no '%' *)
Lemma pass1_ok_text : forall l, Forall (fun c => c <> 37) l -> zlength l <= INT_MAX -> pass1_ok (l ++ [0]) = true.
Proof.
  intros l H HL. destruct (lit_run_len l H) as [L [r E]]. unfold pass1_ok. rewrite E.
  rewrite (proj2 (Z.leb_le (zlength (lit_run (l ++ [0]))) INT_MAX)) by (unfold zlength in *; lia).
  reflexivity.
Qed.

(** the first slot of a va area, as one read-only cell *)
Lemma va_slot0 : forall (m : mem) VA w ws, va_area m VA (w :: ws) -> ro_cells bsegs m VA [C8 w].
Proof.
  intros m VA w ws H. unfold va_area in H. cbn [u64s] in H. apply bytes_at_app in H. destruct H as [H _].
  split; [split; exact I|]. cbn [cells_bytes cbytes]. rewrite app_nil_r. exact H.
Qed.

(** a C string through the first slot, after the interceptor's writes: printf_core's "%s" argument *)
Lemma sarg_arg_ok_v : forall m m' lo usp D dn (w : word) ws s slack,
  sarg m lo usp (bv_unsigned w) s slack -> munch [(lo, usp); (D, D + Z.of_nat dn)] m m' ->
  (bv_unsigned w + zlength s + 1 + zlength slack <= D \/ D + Z.of_nat dn <= bv_unsigned w) ->
  (D + Z.of_nat dn <= SHADOW_LO \/ SHADOW_HI <= D) ->
  kHighShadowEnd + 8 <= lo -> lo + 232 <= usp ->
  args_ok lo lo 0 m' lo usp lo (w :: ws) [PA_s s].
Proof.
  intros m m' lo usp D dn w ws s slack (BY & NZ & PAD & S0 & SEP & SH & CK) MU SD DSH HS LU.
  unfold kHighShadowEnd, SHADOW_LO, SHADOW_HI in *.
  pose proof (zlength_nonneg s). pose proof (zlength_nonneg slack).
  cbn [args_ok arg_ok]. split; [| destruct ws; exact I]. exists slack.
  split.
  { eapply bytes_at_transport; [exact BY | exact MU |]. cbn [disjoint_from].
    unfold zb, zlength in *. rewrite length_app, length_map in *. cbn [length] in *. lia. }
  split; [exact NZ|]. split; [exact PAD|]. split; [exact S0|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  apply (chkr_munch _ m m' _ _ CK MU). intros ?x ?Hx. cbn [outside]. unfold SHADOW_LO, SHADOW_HI in *. lia.
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

(* ------------------------------------------------------------------------- *)
(* printf_common's silence: the interceptor's own call and the vfprintf one   *)
(* ------------------------------------------------------------------------- *)

Local Ltac q16 := lazymatch goal with H : ?u mod 16 = 0 |- _ => clear - H; Z.div_mod_to_equations; lia end.
Local Ltac outs := intros ?x ?Hx; cbn [outside]; first [ split; [lia | exact I] | split; [lia|]; split; [lia | exact I] ].

(** "%d" / "%f" / "%c" (static): the interceptor's own printf_common call *)
Lemma pcom_v_dlast : forall lo A VA usp (m : mem) dl, dlast_stmt dl -> length dl = 2%nat ->
  cstr_at m A (zb8 dl) -> A + 3 <= lo -> chk_ok m A 3 -> pctx m ->
  lo <= usp - IVSN_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 -> usp mod 16 = 0 -> 0 <= VA < 2^63 ->
  pcom_ok lo A VA (usp + -IVSN_FRAME) [(usp - IVSNW_DEPTH, usp)] m.
Proof using RIP.
  intros lo A VA usp m dl SEG LEN CS AB CK PX LO HS Q47 Q16 VA0. unfold IVSN_DEPTH, IVSN_FRAME in *.
  apply (pcom_ok_dlast RIP lo A VA (usp + -2160) [(usp - IVSNW_DEPTH, usp)] m dl); rewrite ?LEN; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
    first [ exact SEG | lia | exact CS | exact CK | exact PX | outs | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | (unfold kHighShadowEnd in *; lia) ].
Qed.

(** "%d" / "%f" / "%c" (static): the vfprintf interceptor's call, wherever REAL vsnprintf puts it *)
Lemma vf_v_dlast : forall lo A VA usp D dn (m : mem) dl, dlast_stmt dl -> length dl = 2%nat ->
  cstr_at m A (zb8 dl) -> 65536 <= A -> A + 3 <= STATIC_SPLIT -> A + 3 <= lo -> chk_ok m A 3 -> pctx m ->
  dst_apart lo usp D dn -> kHighShadowEnd + 8 <= lo -> 0 <= VA < 2^63 ->
  vf_silent lo A VA usp D dn m.
Proof using RIP.
  intros lo A VA usp D dn m dl SEG LEN CS A64 AS AB CK PX DA HS VA0.
  unfold vf_silent. intros usp' m' MU WM L1 L2 L3 L4.
  pose proof (pc_apart_vsn lo usp D dn DA HS) as PCW. pose proof DA as (DA1 & DA2 & _).
  unfold STATIC_SPLIT, GLOBALS_TOP in *.
  apply (pcom_ok_dlast RIP lo A VA (usp' + -48) [(usp' - IVFW_DEPTH, usp')] m' dl); rewrite ?LEN;
    cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
    first [ exact SEG | lia
          | (apply (cstr_keep _ m m' A _ MU CS); rewrite length_zb8, LEN; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; outs)
          | (apply (chk_keep _ m m' _ _ MU CK); first [lia | exact PCW])
          | exact (pctx_keep _ m m' MU WM PX PCW)
          | outs
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | (unfold kHighShadowEnd in *; lia) ].
Qed.

(** "%s" (static) of the C string the first va slot points to: the interceptor's own call *)
Lemma pcom_v_s : forall lo A VA usp (m : mem) S (str : list byte),
  cstr_at m A (zb8 [37; 115]) -> A + 3 <= lo -> chk_ok m A 3 -> pctx m ->
  ro_cells bsegs m VA [C8 (Z_to_bv 64 S)] -> usp <= VA -> VA + 8 < 2^63 -> str_ok m lo usp S str ->
  lo <= usp - IVSN_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  pcom_ok lo A VA (usp + -IVSN_FRAME) [(usp - IVSNW_DEPTH, usp)] m.
Proof using RIP.
  intros lo A VA usp m S str CS AB CK PX SL QV VH (CSS & S0 & SSEP & SH & CKS) LO HS Q47 Q16.
  unfold IVSN_DEPTH, IVSN_FRAME in *.
  apply (pcom_ok_s RIP lo A VA (usp + -2160) [(usp - IVSNW_DEPTH, usp)] m S str);
    first [ exact CS | exact CK | exact PX | exact SL | exact CSS | exact S0 | exact SH | exact CKS | lia
          | (destruct SSEP; [left | right]; lia)
          | outs
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | (unfold kHighShadowEnd in *; lia) ].
Qed.

(** "%s" (static) of a C string at or above the va area: the vfprintf interceptor's call (REAL vsnprintf may call it
    at any stack pointer up to the va area, so the string must lie above that, as the caller's strings do) *)
Lemma vf_v_s : forall lo A VA usp D dn (m : mem) S (str : list byte) nslots,
  cstr_at m A (zb8 [37; 115]) -> 65536 <= A -> A + 3 <= STATIC_SPLIT -> A + 3 <= lo -> chk_ok m A 3 -> pctx m ->
  ro_cells bsegs m VA [C8 (Z_to_bv 64 S)] -> usp <= VA -> VA + 8 < 2^63 -> 1 <= nslots ->
  (D + Z.of_nat dn <= VA \/ VA + 8 * nslots <= D) ->
  str_ok m lo usp S str -> VA <= S -> (S + Z.of_nat (length str) + 1 <= D \/ D + Z.of_nat dn <= S) ->
  dst_apart lo usp D dn -> kHighShadowEnd + 8 <= lo ->
  vf_silent lo A VA usp D dn m.
Proof using RIP.
  intros lo A VA usp D dn m S str nslots CS A64 AS AB CK PX SL QV VH NS DVA SOK VS SD DA HS.
  unfold vf_silent. intros usp' m' MU WM L1 L2 L3 L4.
  pose proof (pc_apart_vsn lo usp D dn DA HS) as PCW. pose proof DA as (DA1 & DA2 & _).
  unfold STATIC_SPLIT, GLOBALS_TOP in *.
  assert (KEEP : str_ok m' lo usp' S str).
  { destruct SOK as (CS0 & S0 & SEP & SH & CK0).
    split; [apply (cstr_keep _ m m' S str MU CS0); intros x Hx; cbn [outside]; split; [lia|]; split; [lia | exact I]|].
    split; [exact S0|]. split; [right; lia|]. split; [exact SH|].
    apply (chk_keep _ m m' _ _ MU CK0); [lia | lia | exact PCW]. }
  destruct KEEP as (CSS & S0 & SSEP & SH & CKS).
  assert (SL' : ro_cells bsegs m' VA [C8 (Z_to_bv 64 S)]).
  { apply (ro_cells_agree bsegs m m' _ _ SL). apply (agree_of_munch _ _ _ _ MU). intros x Hx.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. cbn [outside].
    split; [lia|]. split; [lia | exact I]. }
  apply (pcom_ok_s RIP lo A VA (usp' + -48) [(usp' - IVFW_DEPTH, usp')] m' S str);
    first [ (apply (cstr_keep _ m m' A _ MU CS); cbn [length zb8 map Z.of_nat Pos.of_succ_nat Pos.succ]; outs)
          | (apply (chk_keep _ m m' _ _ MU CK); first [lia | exact PCW])
          | exact (pctx_keep _ m m' MU WM PX PCW)
          | exact SL' | exact CSS | exact S0 | exact SH | exact CKS
          | (destruct SSEP; [left | right]; lia)
          | outs
          | (intros x Hx; cbn [outside]; split; [destruct SSEP; lia | exact I])
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | lia ].
Qed.

(** a text with no '%', static or above the stack pointer: the interceptor's own call *)
Lemma pcom_v_txt : forall lo A VA usp (m : mem) (l : list Z), (1 <= length l)%nat -> txt_ok l = true ->
  cstr_at m A (zb8 l) -> (A + Z.of_nat (length l) + 1 <= lo \/ usp <= A) -> A + Z.of_nat (length l) + 1 <= 2^47 ->
  chk_ok m A (Z.of_nat (length l) + 1) -> pctx m ->
  lo <= usp - IVSN_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 -> usp mod 16 = 0 -> 0 <= VA < 2^63 ->
  pcom_ok lo A VA (usp + -IVSN_FRAME) [(usp - IVSNW_DEPTH, usp)] m.
Proof using RIP.
  intros lo A VA usp m l L1 OK CS AB AH CK PX LO HS Q47 Q16 VA0. unfold IVSN_DEPTH, IVSN_FRAME in *.
  apply (pcom_ok_txt RIP lo A VA (usp + -2160) [(usp - IVSNW_DEPTH, usp)] m l);
    first [ exact L1 | exact OK | exact CS | exact AH | exact CK | exact PX
          | (destruct AB; [left | right]; lia)
          | (intros ?x ?Hx; cbn [outside]; split; [destruct AB; lia | exact I])
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | lia | (unfold kHighShadowEnd in *; lia) ].
Qed.

(** a text with no '%': the vfprintf interceptor's call *)
Lemma vf_v_txt : forall lo A VA usp D dn (m : mem) (l : list Z), (1 <= length l)%nat -> txt_ok l = true ->
  cstr_at m A (zb8 l) -> (A + Z.of_nat (length l) + 1 <= lo \/ VA <= A) -> usp <= VA ->
  A + Z.of_nat (length l) + 1 <= 2^47 -> 65536 <= A ->
  (D + Z.of_nat dn <= A \/ A + Z.of_nat (length l) + 1 <= D) ->
  chk_ok m A (Z.of_nat (length l) + 1) -> pctx m ->
  dst_apart lo usp D dn -> kHighShadowEnd + 8 <= lo -> 0 <= VA < 2^63 ->
  vf_silent lo A VA usp D dn m.
Proof using RIP.
  intros lo A VA usp D dn m l L1 OK CS AB QV AH A64 DA' CK PX DA HS VA0.
  unfold vf_silent. intros usp' m' MU WM L1' L2 L3 L4.
  pose proof (pc_apart_vsn lo usp D dn DA HS) as PCW.
  assert (AP : forall x, A <= x < A + (Z.of_nat (length (zb8 l)) + 1) -> outside [(lo, usp); (D, D + Z.of_nat dn)] x).
  { intros x Hx. rewrite length_zb8 in Hx. cbn [outside]. split; [destruct AB; lia|]. split; [destruct DA'; lia | exact I]. }
  apply (pcom_ok_txt RIP lo A VA (usp' + -48) [(usp' - IVFW_DEPTH, usp')] m' l);
    first [ exact L1 | exact OK | exact AH
          | (apply (cstr_keep _ m m' A _ MU CS); exact AP)
          | (apply (chk_keep _ m m' _ _ MU CK); first [lia | exact PCW])
          | exact (pctx_keep _ m m' MU WM PX PCW)
          | (destruct AB; [left | right]; lia)
          | (intros ?x ?Hx; cbn [outside]; split; [destruct AB; lia | exact I])
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | lia | (unfold kHighShadowEnd in *; lia) ].
Qed.

(** the empty format: the interceptor's own call *)
Lemma pcom_v_empty : forall lo A VA usp (m : mem),
  bytes_at bsegs m A [z8] -> 0 <= A -> (A + 1 <= lo \/ usp <= A) -> A + 1 <= 2^47 -> chk_ok m A 1 -> pctx m ->
  lo <= usp - IVSN_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 -> usp mod 16 = 0 -> 0 <= VA < 2^63 ->
  pcom_ok lo A VA (usp + -IVSN_FRAME) [(usp - IVSNW_DEPTH, usp)] m.
Proof using RIP.
  intros lo A VA usp m BY A0 AB AH CK PX LO HS Q47 Q16 VA0. unfold IVSN_DEPTH, IVSN_FRAME in *.
  apply (pcom_ok_empty RIP lo A VA (usp + -2160) [(usp - IVSNW_DEPTH, usp)] m);
    first [ exact BY | exact A0 | exact AH | exact CK | exact PX
          | (destruct AB; [left | right]; lia)
          | (intros ?x ?Hx; cbn [outside]; split; [destruct AB; lia | exact I])
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | lia | (unfold kHighShadowEnd in *; lia) ].
Qed.

(** the empty format: the vfprintf interceptor's call *)
Lemma vf_v_empty : forall lo A VA usp D dn (m : mem),
  bytes_at bsegs m A [z8] -> 0 <= A -> (A + 1 <= lo \/ VA <= A) -> usp <= VA -> A + 1 <= 2^47 ->
  (D + Z.of_nat dn <= A \/ A + 1 <= D) -> chk_ok m A 1 -> pctx m ->
  dst_apart lo usp D dn -> kHighShadowEnd + 8 <= lo -> 0 <= VA < 2^63 ->
  vf_silent lo A VA usp D dn m.
Proof using RIP.
  intros lo A VA usp D dn m BY A0 AB QV AH DA' CK PX DA HS VA0.
  unfold vf_silent. intros usp' m' MU WM L1' L2 L3 L4.
  pose proof (pc_apart_vsn lo usp D dn DA HS) as PCW.
  apply (pcom_ok_empty RIP lo A VA (usp' + -48) [(usp' - IVFW_DEPTH, usp')] m');
    first [ exact A0 | exact AH
          | (apply (bytes_at_agree bsegs m m' _ _ BY); apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx;
             cbn [length Z.of_nat Pos.of_succ_nat] in Hx; cbn [outside];
             split; [destruct AB; lia|]; split; [destruct DA'; lia | exact I])
          | (apply (chk_keep _ m m' _ _ MU CK); first [lia | exact PCW])
          | exact (pctx_keep _ m m' MU WM PX PCW)
          | (destruct AB; [left | right]; lia)
          | (intros ?x ?Hx; cbn [outside]; split; [destruct AB; lia | exact I])
          | (apply pc_apart_stack; unfold kHighShadowEnd in *; lia)
          | q16 | lia | (unfold kHighShadowEnd in *; lia) ].
Qed.

(* ------------------------------------------------------------------------- *)
(* The whole call at each format                                              *)
(* ------------------------------------------------------------------------- *)

(* a side condition over the layout's constants and literal lengths *)
Local Ltac knum := unfold IVSN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd, SHADOW_LO, SHADOW_HI, fmt_ok in *;
  unfold zlength in *; cbn [length] in *; lia.

Lemma txt_ok_of : forall l, Forall (fun c => 0 < c < 256 /\ c <> 37) l -> txt_ok l = true.
Proof.
  intros l F. unfold txt_ok. apply forallb_forall. intros c Hc. rewrite Forall_forall in F.
  destruct (F c Hc) as [[H1 H2] H3].
  rewrite (proj2 (Z.ltb_lt 0 c) H1), (proj2 (Z.ltb_lt c 256) H2), (proj2 (Z.eqb_neq c 37) H3). reflexivity.
Qed.

(** "%d" (t = 100) or "%c" (t = 99) of an int in the first va slot *)

(** "%f" of a promoted double in the first va slot *)

(** "%s" of the C string the first va slot points to, at or above the va area *)

(** a text with no '%' (possibly empty), static or at or above the va area, and no arguments *)

End WithRIP.
