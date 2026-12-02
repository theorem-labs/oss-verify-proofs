(* SPDX-License-Identifier: MIT *)
(* gz_open's snprintf(q, n, "%s", s) through the ASan interceptor, text kept, in GzFPA's world:
   printf's model of "%s" (the text is the string), the string as printf_core's argument, and isnp_s, ISn.isnprintf_c
   at that format from the string's facts at the entry memory. *)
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzC3B Require Import IWalk IVsn PcomOk ISnWalk ISn ISnFmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* every comparison and max of the goal that lia decides, rewritten to its value *)
Local Ltac zcmp :=
  repeat match goal with
  | |- context [Z.ltb ?a ?b] =>
      first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia]
  | |- context [Z.leb ?a ?b] =>
      first [rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia]
  | |- context [Z.max ?a ?b] => first [rewrite (Z.max_r a b) by lia | rewrite (Z.max_l a b) by lia]
  end.

(** "%s"'s pieces: the string, after [cnt] bytes of output *)
Lemma conv_pieces_s_at : forall cnt s, 0 <= cnt -> zlength s < INT_MAX - cnt ->
  conv_pieces cnt {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 115; d_ty := T_PTR |} (PA_s s)
  = Some ([[]; s], cnt + zlength s).
Proof.
  intros cnt s Hc Hs. pose proof (zlength_nonneg s) as H0.
  unfold conv_pieces. cbn [d_fl d_w d_p d_xp d_t d_ty].
  unfold PrintfModel.T_PTR, T_PTR, LEFT_ADJ, ZERO_PAD, INT_MAX in *.
  cbn [Z.eqb Pos.eqb Z.land Z.lnot Z.pred Pos.pred_double negb andb Z.ltb Z.compare Pos.compare Pos.compare_cont].
  zcmp. cbn [andb negb].
  rewrite firstn_all2 by (unfold zlength in *; lia).
  unfold tail_pieces, pad_pieces. cbv zeta. unfold INT_MAX, LEFT_ADJ, ZERO_PAD.
  change (zlength (@nil Z)) with 0.
  cbn [Z.land Z.lor Z.lxor Z.lnot Z.pred Pos.pred_double Z.eqb Pos.eqb negb orb Z.sub Z.add Z.opp Z.pos_sub
       Pos.land Pos.lor Pos.lxor Pos.ldiff Z.ldiff].
  zcmp. cbv beta iota zeta. cbn [app]. f_equal.
Qed.

Lemma conv_pieces_s : forall s, zlength s < INT_MAX ->
  conv_pieces 0 {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 115; d_ty := T_PTR |} (PA_s s)
  = Some ([[]; s], zlength s).
Proof.
  intros s Hs. pose proof (zlength_nonneg s) as H0.
  unfold conv_pieces. cbn [d_fl d_w d_p d_xp d_t d_ty].
  unfold PrintfModel.T_PTR, T_PTR, LEFT_ADJ, ZERO_PAD, INT_MAX in *.
  cbn [Z.eqb Pos.eqb Z.land Z.lnot Z.pred Pos.pred_double negb andb Z.ltb Z.compare Pos.compare Pos.compare_cont].
  zcmp. cbn [andb negb].
  rewrite firstn_all2 by (unfold zlength in *; lia).
  unfold tail_pieces, pad_pieces. cbv zeta. unfold INT_MAX, LEFT_ADJ, ZERO_PAD.
  change (zlength (@nil Z)) with 0.
  cbn [Z.land Z.lor Z.lxor Z.lnot Z.pred Pos.pred_double Z.eqb Pos.eqb negb orb Z.sub Z.add Z.opp Z.pos_sub
       Pos.land Pos.lor Pos.lxor Pos.ldiff Z.ldiff].
  zcmp. cbv beta iota zeta. cbn [app]. f_equal.
Qed.

Lemma pieces_s : forall s, zlength s < INT_MAX ->
  printf_pieces [37; 115; 0] [PA_s s] = Some ([[]; []; s], zlength s).
Proof.
  intros s Hs. unfold printf_pieces. cbn [Datatypes.length].
  change (printf_pieces_loop 3 [37; 115; 0] [PA_s s] 0) with
    (let? (ps1, cnt') := conv_pieces 0 {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 115; d_ty := T_PTR |} (PA_s s) in
     let? (ps, r) := printf_pieces_loop 1 [0] [] cnt' in Some ([] :: ps1 ++ ps, r)).
  rewrite (conv_pieces_s s Hs). reflexivity.
Qed.

Lemma model_s : forall s, zlength s <= SN_CAP ->
  printf_model OUT_sn OUTFP_sn [37; 115; 0] [PA_s s] [] = ITree.Ret (Ok (zlength s, s)).
Proof.
  intros s Hs.
  unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A.F_printf_iface.SN_CAP,
    OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.P.F_printf_iface.SN_CAP in *.
  rewrite (printf_model_sn _ _ [[]; []; s] (zlength s)).
  - cbn [concat app]. rewrite app_nil_r. reflexivity.
  - apply pieces_s. unfold INT_MAX. lia.
  - cbn [concat app]. rewrite app_nil_r.
    unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A.F_printf_iface.SN_CAP,
      OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.P.F_printf_iface.SN_CAP. lia.
Qed.

(** a string of nonzero codes has no NUL byte *)
Lemma zb_nz : forall s, Forall (fun c => 0 < c < 256) s -> ~ In z8 (zb s).
Proof.
  intros s F H. unfold zb in H. apply in_map_iff in H. destruct H as (c & E & Hin).
  rewrite Forall_forall in F. specialize (F c Hin).
  apply (f_equal (@bv_unsigned 8)) in E. unfold z8 in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E.
  change (bv_modulus 8) with 256 in E. rewrite Z.mod_small in E by lia. rewrite Zmod_0_l in E. lia.
Qed.

(** a C string [s] at S as printf_core's "%s" argument: its bytes, its NUL and the readable bytes up to the next
    8-aligned address ([slack]), outside the frames [lo, usp), below 2^47, and checkable *)
Definition sarg (m : mem) (lo usp S : Z) (s : list Z) (slack : list byte) : Prop :=
  bytes_at bsegs m S (zb s ++ Z_to_bv 8 0 :: slack) /\ Forall (fun c => 0 < c < 256) s
  /\ (- (S + zlength s + 1)) mod 8 <= zlength slack /\ 0 < S
  /\ (S + zlength s + 1 + zlength slack <= lo \/ usp <= S) /\ S + zlength s + 1 + zlength slack < 2^47
  /\ chkr m S (zlength s + 1).

Lemma sarg_str_ok : forall m lo usp S s slack, sarg m lo usp S s slack -> str_ok m lo usp S (zb s).
Proof.
  intros m lo usp S s slack (BY & NZ & PAD & S0 & SEP & SH & CK).
  assert (LZ : Z.of_nat (length (zb s)) = zlength s) by (unfold zb, zlength; rewrite length_map; reflexivity).
  pose proof (zlength_nonneg slack) as SL0.
  split.
  { split; [| exact (zb_nz s NZ)].
    replace (zb s ++ Z_to_bv 8 0 :: slack) with ((zb s ++ [z8]) ++ slack) in BY by (rewrite <- app_assoc; reflexivity).
    apply bytes_at_app in BY. exact (proj1 BY). }
  rewrite LZ. split; [exact S0|]. split; [lia|]. split; [lia|]. exact (chkr_chk_ok _ _ _ CK).
Qed.

(** after the interceptor's writes (its frames and the destination), the string is printf_core's argument *)
Lemma sarg_arg_ok : forall m m' lo usp D dn S s slack (a4 a5 a6 a7 : word),
  sarg m lo usp S s slack -> munch [(lo, usp); (D, D + Z.of_nat dn)] m m' ->
  (S + zlength s + 1 + zlength slack <= D \/ D + Z.of_nat dn <= S) -> (D + Z.of_nat dn <= SHADOW_LO \/ SHADOW_HI <= D) ->
  kHighShadowEnd + 8 <= lo -> lo + 232 <= usp ->
  args_ok lo lo 0 m' lo usp lo [Z_to_bv 64 S; a4; a5; a6; a7] [PA_s s].
Proof.
  intros m m' lo usp D dn S s slack a4 a5 a6 a7 (BY & NZ & PAD & S0 & SEP & SH & CK) MU SD DSH HS LU.
  unfold kHighShadowEnd, SHADOW_LO, SHADOW_HI in *.
  pose proof (zlength_nonneg s). pose proof (zlength_nonneg slack).
  assert (ES : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
  cbn [args_ok arg_ok]. split; [| exact I]. exists slack. rewrite ES.
  split.
  { eapply bytes_at_transport; [exact BY | exact MU |]. cbn [disjoint_from].
    unfold zb, zlength in *. rewrite length_app, length_map in *. cbn [length] in *. lia. }
  split; [exact NZ|]. split; [exact PAD|]. split; [exact S0|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  apply (chkr_munch _ m m' _ _ CK MU). intros ?x ?Hx. cbn [outside]. unfold SHADOW_LO, SHADOW_HI in *. lia.
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

(* a side condition over the layout's constants and literal lengths *)
Local Ltac knum := unfold ISN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd, SHADOW_LO, SHADOW_HI in *;
  unfold zlength in *; cbn [length] in *; lia.

(** gz_open's snprintf(D, n, "%s", S): the interceptor's whole call, the text kept (ISn.isnprintf_c at that format) *)
Theorem isnp_s : forall (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (usp D n A : Z) (dn : nat) (junkd : list byte) (lo : Z) (canary : word)
    (S : Z) (s : list Z) (slack : list byte),
  rw_cells bsegs m D [CB dn junkd] ->
  bytes_at bsegs m A (zb [37; 115; 0]) -> chkr m A 3 -> 65536 <= A -> A + 3 <= STATIC_SPLIT ->
  sarg m lo usp S s slack -> (S + zlength s + 1 + zlength slack <= D \/ D + Z.of_nat dn <= S) ->
  zlength s <= 80 -> (length s < dn)%nat -> zlength s <= n - 1 -> 1 <= n < 2^31 ->
  stk bsegs m lo usp -> lo <= usp - ISN_DEPTH -> GLOBALS_TOP <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  ssp_cells m canary -> mem_inv bsegs m -> frm0 fc ->
  dst_apart lo usp D dn -> D + Z.of_nat dn < 2^47 -> kHighShadowEnd + 8 <= lo -> ictx m ->
  (forall p n, lo <= p -> p + n <= usp -> chkr m p n) -> rod_chk m -> chkr m D n ->
  rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
  evt bsegs (isn_c_post ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd (zlength s) s lo canary m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) (Z_to_bv 64 S)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x473c8) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until slack. intros DST BY CKA A64 AS SA SD SL ROOM Hn Hn1 ST LO GLO SPH S16 SSP MI FRM DA DHI HS IC STKC ROD CHD
    RODF FRX PFC VSN.
  pose proof DA as (DA1 & DA2 & DA3).
  pose proof (sarg_str_ok _ _ _ _ _ _ SA) as SOK.
  assert (PCX : pctx m) by (destruct IC as ((G2 & G1 & RM & SHC & RI) & _ & _ & M2S); split; [exact M2S| split; assumption]).
  assert (CS : cstr_at m A (zb8 [37; 115])).
  { split; [exact BY|]. intros [E|[E|[]]]; apply (f_equal (@bv_unsigned 8)) in E; unfold z8 in E; vm_compute in E; discriminate. }
  pose proof (chkr_chk_ok _ _ _ CKA) as CKA'.
  pose proof SA as (_ & _ & _ & S0 & SSEP & SSH & _).
  pose proof (zlength_nonneg s). pose proof (zlength_nonneg slack).
  assert (LZ : Z.of_nat (length (zb s)) = zlength s) by (unfold zb, zlength; rewrite length_map; reflexivity).
  apply (isnprintf_c RIP) with (fmt := [37; 115; 0]) (args := [PA_s s]) (F0 := lo) (B0 := lo) (BS0 := 0) (ap0 := lo);
    first [ exact DST | exact BY | exact ST | exact SSP | exact MI | exact FRM | exact IC | exact STKC | exact ROD | exact CHD
          | exact RODF | exact FRX | exact PFC | exact VSN | exact DA1 | exact DA2 | exact DA3 | exact CKA | reflexivity
          | (lazymatch goal with |- Forall _ _ => repeat constructor; lia end)
          | (lazymatch goal with |- forall _, munch _ _ _ -> args_ok _ _ _ _ _ _ _ _ _ =>
               intros m' MU'; apply (sarg_arg_ok m m' lo usp D dn S s slack);
               first [exact SA | exact MU' | exact SD | exact DA3 | knum] end)
          | (apply model_s; unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A.F_printf_iface.SN_CAP,
               OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.P.F_printf_iface.SN_CAP; lia)
          | (lazymatch goal with |- vsn_fp_ok _ _ => unfold vsn_fp_ok; intros; cbn; constructor end)
          | (apply (pcom_ok_sn_s RIP lo A usp a4 a5 a6 a7 m S (zb s)); first [exact CS | exact CKA' | exact PCX | exact SOK | knum])
          | (apply (vf_silent_sn_s RIP lo A usp D dn a4 a5 a6 a7 m S (zb s)); first [exact CS | exact CKA' | exact PCX | exact SOK
                                                                         | exact DA | (rewrite LZ; destruct SD; [left | right]; lia)
                                                                         | knum])
          | knum ].
Qed.
End WithRIP.
