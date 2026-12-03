(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                            md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(*                           (          s1b): this text's conflict blocks resolved by                        (B steps kept, A's n = 0 lines placed; block 1 = OURS), for hand-back to               *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                          md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (10) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_copy.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb a154888ad1e8b3ddf4dcb6fb5bc13a6b *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_tab.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastCtx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_adler32_kitA.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27).
Import Zg_inffast_copy (srcn, srcn_succ, srcn_le, OBT, obt_step, icset_outbuf_twice, ic_outbuf_set).
Import Z_infl_c_pure.

Ltac fnorm := cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob fdrop].

Definition ffromB (X : ictx) (fr : fromptr) : Z := faddr (il_Aw (ix_L X)) (il_NO (ix_L X)) fr.
Lemma ffromB_succ : forall X fr, ffromB X (from_succ fr) = ffromB X fr + 1.
Proof. intros X [i|j]; cbn; unfold ffromB; cbn; lia. Qed.
Lemma ffromB_add : forall X fr k, ffromB X (fr_add fr k) = ffromB X fr + Z.of_nat k.
Proof. intros X fr k. unfold ffromB. apply faddr_add. Qed.

Ltac reg_num n k :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    let v := lazymatch n with
      | 1 => x1 | 5 => x5 | 6 => x6 | 7 => x7 | 10 => x10 | 11 => x11 | 13 => x13 | 14 => x14 | 15 => x15 | 19 => x19
      | 24 => x24 | 28 => x28 | 29 => x29 | 30 => x30 end in
    lazymatch v with Z_to_bv _ ?a => k a end).

Ltac sh_reg n ACC RS OK BB := reg_num n ltac:(fun a => sh_fact ACC a RS OK BB).

Section RTS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section CP.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).
Let L := ix_L X.
Let xx := ffx_of s c r.

Definition CPSB : Prop :=
  ix_ok X /\ (is_window_blk s <> None -> ix_hasw X = true) /\ (is_window_blk s <> None -> arr_len (is_window s) = iwsz s)   (* [N4a] *)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)
  /\ Z.of_nat (length (ix_rest0 X)) < 2^31
  /\ is_wbits s = ix_wb X   (* [N4a] *)
  /\ out_live X.   (* n = 0: inflate_fast's room is a live chunk (a frame-slot room is shorter than 258 bytes) *)

Lemma src_acc1B : forall (m : mem) out fr n, CPSB -> IΣ RT X Σ -> ART RT Σ m -> srcn s out fr n -> 1 <= n ->
  out <= Z.of_nat (length (ix_rest0 X)) -> acc bsegs m (ffromB X fr) 1.
Proof.
  intros m out fr n (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV) HS HA SR Hn Ho. destruct fr as [i|j]; cbn in SR; unfold ffromB; cbn [faddr].   (* [N4a]         P4: r9b's Cwb *)
  - destruct SR as (NWB & Hi & Hin). pose proof (ix_win_live RT X Σ XO HS (Whas NWB)) as INw.
    unfold iwsz in Hin; rewrite Cwb in Hin.   (* [N4a] r9b's src_acc1 step *)
    apply (acc_sub bsegs m (il_Aw (ix_L X)) (2 ^ ix_wb X)); [exact (proj2 (af_acc_live RT AF Σ m _ _ HA INw))| lia| lia].
  - apply (out_acc1B RT AF X Σ m j); [exact OLV| exact HS| exact HA| lia].
Qed.

(* [N4a]         P4 resolve: BOTH (the both lineage's ff_src_readB; r9b's Cwb step is carried into src_acc1B above) *)
Lemma ff_src_readB : forall ob out fr n (me m : mem) a,
  CPSB -> FOUTB X c ob out m -> iwin bsegs me (ix_L X) s -> munch (ffWlB X) me m -> wmono bsegs me m ->
  0 <= out <= Z.of_nat (length (ix_rest0 X)) -> OBT ob out -> srcn s out fr n -> 1 <= n -> a = wa (ffromB X fr) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (fval (is_window s) ob fr)] /\ 0 <= fval (is_window s) ob fr < 256.
Proof.
  intros ob out fr n me m a (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV) OUT Gwin MUf WMf Hout HOBT SR Hn ->. unfold FOUTB in OUT.
  destruct fr as [i|j]; cbn [fval]; cbn in SR.
  - destruct SR as (NWB & Hi & Hin). pose proof (Whas NWB) as HASW. pose proof (xo_win _ XO HASW) as XW. pose proof (xo_ow _ XO HASW) as OW.
    pose proof (xo_stack _ XO) as XSt. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in OW.
    apply (iwin_munch bsegs me m (ix_L X) s (ffWlB X)) in Gwin; [| exact MUf | intros _; unfold ffWlB, iwsz; rewrite Cwb; cbn [disjoint_from]; lia ].
(* [N4a] *)
    unfold iwin in Gwin. destruct (is_window_blk s) eqn:EWB; [|exfalso; apply NWB; reflexivity].
    pose proof (Wlen NWB) as WL.
    assert (RB : 0 <= arr_get (is_window s) i < 256) by (apply Bwin; lia). split; [|exact RB].
    apply (u8arr_read bsegs m (il_Aw (ix_L X)) (av8 (is_window s) (iwsz s)) i); [exact Gwin| apply av8_nth; lia| lia| unfold ffromB; cbn; reflexivity].
(* [N4a] *)
  - assert (RB : 0 <= arr_get ob j < 256) by (apply HOBT; lia). split; [|exact RB].
    apply (u8arr_read bsegs m (il_NO (ix_L X)) (Z_infl_defs.iout_bytes (ix_rest0 X) (icset_outbuf c ob) out) j); [exact OUT| | lia| unfold ffromB; cbn; reflexivity].
    rewrite (Z_infl_defs2.iout_bytes_nth (ix_rest0 X) (icset_outbuf c ob) out j) by lia. reflexivity.
Qed.

Lemma ffromB_range : forall out fr n, CPSB -> srcn s out fr n -> 0 <= n -> out + n <= Z.of_nat (length (ix_rest0 X)) ->
  0 < ffromB X fr /\ ffromB X fr + n <= ix_lo X.
Proof.
  intros out fr n (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV) SR Hn Hon. destruct fr as [i|j]; cbn in SR; unfold ffromB; cbn [faddr].
  - destruct SR as (NWB & Hi & Hin). pose proof (xo_win _ XO (Whas NWB)). unfold iwsz in Hin. rewrite Cwb in Hin. lia.
(* [N4a] *)
  - pose proof (xo_no _ XO). lia.
Qed.

Definition FFCC (fin hold bits : Z) (pc : Z) (x5 x6 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 : word) (m : mem) : machine_state :=
  MS (mkR (wz 31) (wz (ff_spB X)) (ix_gp X) (ix_tp X) x5 x6 x7
          (wz (18446744073709551615 - cp_addr haII L (is_lencode s))) (wz (18446744073709551615 - cp_addr haII L (is_distcode s))) x10 x11 (wz (il_S L))
          (wz (il_NI L + fin)) x14 x15 (wz (il_NO L + x_end xx))
          (wz (cp_addr haII L (is_lencode s))) (wz (il_NI L + x_last xx)) x19 (wz SHB)
          (wz 2) (wz (il_As L)) (wz 63) x24
          (wz hold) (wz bits) (wz (cp_addr haII L (is_distcode s))) x28 x29 x30 (wz (-1)))
     F (wz pc) fc None m (seg_rom bsegs).

Lemma FFCC_intro : forall fin hold bits pc y5 y6 y7 y10 y11 y14 y15 y19 y24 y28 y29 y30
    x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m,
  x5 = y5 -> x6 = y6 -> x7 = y7 -> x10 = y10 -> x11 = y11 -> x14 = y14 -> x15 = y15 -> x19 = y19 -> x24 = y24 -> x28 = y28 -> x29 = y29 -> x30 = y30 ->
  x1 = wz 31 -> x2 = wz (ff_spB X) -> x3 = ix_gp X -> x4 = ix_tp X ->
  x8 = wz (18446744073709551615 - cp_addr haII L (is_lencode s)) -> x9 = wz (18446744073709551615 - cp_addr haII L (is_distcode s)) -> x12 = wz (il_S L) ->
  x13 = wz (il_NI L + fin) -> x16 = wz (il_NO L + x_end xx) -> x17 = wz (cp_addr haII L (is_lencode s)) -> x18 = wz (il_NI L + x_last xx) ->
  x20 = wz SHB -> x21 = wz 2 -> x22 = wz (il_As L) -> x23 = wz 63 ->
  x25 = wz hold -> x26 = wz bits -> x27 = wz (cp_addr haII L (is_distcode s)) -> x31 = wz (-1) ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom bsegs)
  = FFCC fin hold bits pc y5 y6 y7 y10 y11 y14 y15 y19 y24 y28 y29 y30 m.
Proof. intros. subst. reflexivity. Qed.

Definition w3_postB (hold bits fin : Z) (obF : arr) (outF : Z) (me : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 m',
    ms' = FFCB X s c r F fc (mkF fin outF hold bits 0 0 0 (FOut 0) obF) x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 m'
    /\ munch (ffWlB X) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m'
    /\ FOUTB X c obF outF m' /\ OBT obF outF.
End CP.
End RTS.

Ltac cp_rd HS OUT Gwin MUf WMf HOBT SR fr ob out n ae RD RV :=
  lazymatch goal with X : ictx, s : inflate_state, c : icall |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    destruct (ff_src_readB X s c ob out fr n _ m (wa ae) HS OUT Gwin MUf WMf ltac:(lia) HOBT SR ltac:(lia)
                ltac:(unfold wa; first [ f_equal; lia | f_equal; rewrite ?ffromB_succ, ?ffromB_add; cbn [Z.of_nat Pos.to_nat Pos.iter_op Nat.add]; lia
                                        | unfold ffromB; cbn [faddr from_succ]; word_eq_tac ])) as [RD RV]
  end.

Ltac cp_ld RD RV := zs; cbv beta; rewrite (bv8_small _ RV); clear RD.

Ltac cp_st OUT LOB ob out v RV :=
  let SOK := fresh "SOK" in
  lazymatch goal with X : ictx, c : icall |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (u8arr_store_ok bsegs m (il_NO (ix_L X)) _ out (wa (il_NO (ix_L X) + out)) OUT ltac:(rewrite LOB; lia) eq_refl) as SOK;
    zs; rewrite le1_wz_byte by exact RV;
    out_write OUT LOB ob out v; try clear SOK
  end.
Ltac ffregB :=
  first [ reflexivity | f_equal; lia
        | f_equal; rewrite ?ffromB_add, ?ffromB_succ, ?Z2Nat.id by lia; lia
        | f_equal; unfold ffromB; cbn [faddr]; lia
        | try match goal with H : win_addr _ _ = il_Aw _ |- _ => rewrite H end; unfold ffromB; cbn [faddr Z.of_nat Pos.to_nat Pos.iter_op Nat.add];
          first [ Zg_inffast_defs.ffreg | f_equal; rewrite ?Zg_inffast_defs.zext32_swrap, ?Zg_inffast_defs.zext32_land, ?wrap32_id by lia; lia ]
        | Zg_inffast_defs.ffreg ].

Section RTS2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Section W3.
Variables (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (F : bvmap 5 word) (fc : fcsr0).

Local Ltac w3_open HS HSg XO :=
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb & OLV); ix_openk XO; pose proof HSg as (LV & FRS & SP0).
Local Ltac w3_fin MU WM OUT HOBT :=
  apply evt_done; unfold w3_postB; do 12 eexists;
  split; [eapply FFCB_intro; fnorm; unfold ff_spB; ffregB|];
  split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [unfold FOUTB; exact OUT| exact HOBT].

Lemma ffB_w3t : forall fr ob out len hold bits fin obF outF (x5 x7 x10 x11 x14 x19 x28 x29 x30 : word) (me m : mem),
  CPSB X s -> IΣ RT X Σ -> ART RT Σ me -> iwin bsegs me (ix_L X) s -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c ob out m -> mem_inv bsegs m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> (len = 0 \/ len = 1 \/ len = 2) -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> (1 <= len -> srcn s out fr len) ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt bsegs (w3_postB X s c r F fc hold bits fin obF outF me)
    (FFCC X s c r F fc fin hold bits PB_FF_W3T x5 (wz (il_NO (ix_L X) + out)) x7 x10 x11 x14 (wz len) x19 (wz (ffromB X fr)) x28 x29 x30 m).
Proof.
  intros fr ob out len hold bits fin obF outF x5 x7 x10 x11 x14 x19 x28 x29 x30 me m HS HSg HA Gwin MU WM OUT MI Ho Hol Hlen Lob HOBT SRn Rh Rb Rfin EobF EoutF.
  w3_open HS HSg XO.
  unfold FFCC, FOUTB, PB_FF_W3T in *. unfold ff_spB in *.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (xo_win _ XO) as XW.
  assert (AM : forall m', munch (ffWlB X) me m' -> wmono bsegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_of_ffWlB RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWlB in MU, AM.
  subst obF outF.
  zs. br_cases K0.
  {
    assert (E0 : len = 0) by lia. subst len.
    cbn [Z.to_nat cblit]. replace (out + 0) with out by lia. w3_fin MU WM OUT HOBT. }
  pose proof (SRn ltac:(lia)) as SR.
  pose proof (ffromB_range X s out fr len HS SR ltac:(lia) ltac:(lia)) as RFR.

  zs. ustep 0xa9c90. zs. ustep 0xa9c90.

  pose proof (src_acc1B RT AF X Σ s _ out fr len HS HSg (AM _ MU WM) SR ltac:(lia) ltac:(lia)) as ACC.
  sh_fact ACC (ffromB X fr) RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 14 0xa9974.
  pose proof (out_acc1B RT AF X Σ _ out OLV HSg (AM _ MU WM) ltac:(lia)) as ACC.
  sh_fact ACC (il_NO (ix_L X) + out) RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM HOBT SR fr ob out len (ffromB X fr) RD RV. cp_ld RD RV.
  sh_br OK BB 7 0xa9988.
  set (v0 := fval (is_window s) ob fr) in *.
  cp_st OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 HOBT ltac:(lia) RV) as OBT1.
  zs. br_cases K1.
  -
    assert (E1 : len = 1) by lia. subst len. zs. zs.
    subst v0. cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add cblit]. w3_fin MU WM OUT OBT1.
  - assert (E2 : len = 2) by lia. subst len.
    pose proof (srcn_succ s out fr 2 SR ltac:(lia)) as SR1.

    ustep 0xa9c90. ustep 0xa9c90.
    pose proof (src_acc1B RT AF X Σ s _ (out + 1) (from_succ fr) 1 HS HSg (AM _ MU WM) SR1 ltac:(lia) ltac:(lia)) as ACC. rewrite ffromB_succ in ACC.
    sh_fact ACC (ffromB X fr + 1) RS OK BB. clear ACC.
    sh_load RS. sh_br OK BB 14 0xa99a8.
    pose proof (out_acc1B RT AF X Σ _ (out + 1) OLV HSg (AM _ MU WM) ltac:(lia)) as ACC.
    sh_fact ACC (il_NO (ix_L X) + out + 1) RS OK BB. clear ACC.
    sh_load RS.
    cp_rd HS OUT Gwin MU WM OBT1 SR1 (from_succ fr) (arr_set ob out v0) (out + 1) 1 (ffromB X fr + 1) RD RV0. cp_ld RD RV0.
    sh_br OK BB 15 0xa99bc.
    set (v1 := fval (is_window s) (arr_set ob out v0) (from_succ fr)) in *.
    zs. cp_st OUT LOB (arr_set ob out v0) (out + 1) v1 RV0.
    pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
    replace (out + 1 + 1) with (out + 2) in OUT, OBT2 by lia. subst v1 v0.
    zs. cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add cblit]. w3_fin MU WM OUT OBT2.
Qed.

Lemma ffB_w3l : forall k fr0 out0 i fr ob out len hold bits fin obF outF (x5 x7 x11 x14 x19 x28 x29 x30 : word) (me m : mem),
  CPSB X s -> IΣ RT X Σ -> ART RT Σ me -> iwin bsegs me (ix_L X) s -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c ob out m -> mem_inv bsegs m ->
  ffromB X fr = ffromB X fr0 + i -> out = out0 + i -> 0 <= i -> 0 <= out0 ->
  out + len <= Z.of_nat (length (ix_rest0 X)) -> 3 <= len -> len <= 3 * Z.of_nat k -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> srcn s out fr len ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt bsegs (w3_postB X s c r F fc hold bits fin obF outF me)
    (FFCC X s c r F fc fin hold bits 0xa9840 x5 (wz (il_NO (ix_L X) + out0)) x7 (wz i) x11 x14 (wz len) x19 (wz (ffromB X fr0)) x28 x29 x30 m).
Proof.
  intros k. induction k as [|k IH]; intros fr0 out0 i fr ob out len hold bits fin obF outF x5 x7 x11 x14 x19 x28 x29 x30 me m
    HS HSg HA Gwin MU WM OUT MI Efr Eout Hi Ho0 Hol H3 Hk Lob HOBT SR Rh Rb Rfin EobF EoutF; [lia|].
  w3_open HS HSg XO.
  unfold FFCC, FOUTB in *. unfold ff_spB in *.
  pose proof (ffromB_range X s out fr len HS SR ltac:(lia) ltac:(lia)) as RFR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c ob) out ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (xo_win _ XO) as XW.
  assert (AM : forall m', munch (ffWlB X) me m' -> wmono bsegs me m' -> ART RT Σ m') by (intros m' MU' WM'; exact (ART_of_ffWlB RT AF X Σ me m' XO HSg HA MU' WM')).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR0. unfold SHB, K_HIGH_SHADOW_hi in SR0.
  unfold ffWlB in MU, AM.

  zs. zs. ustep 0xa9c90. zs. zs. ustep 0xa9c90.

  pose proof (src_acc1B RT AF X Σ s _ out fr len HS HSg (AM _ MU WM) SR ltac:(lia) ltac:(lia)) as ACC. rewrite Efr in ACC.
  sh_reg 11 ACC RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 7 0xa9868.
  pose proof (out_acc1B RT AF X Σ _ out OLV HSg (AM _ MU WM) ltac:(lia)) as ACC. rewrite Eout in ACC.
  sh_reg 5 ACC RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM HOBT SR fr ob out len (ffromB X fr0 + i) RD RV. cp_ld RD RV.
  sh_br OK BB 29 0xa987c.
  set (v0 := fval (is_window s) ob fr) in *.
  cp_st OUT LOB ob out v0 RV.
  pose proof (obt_step ob out v0 HOBT ltac:(lia) RV) as OBT1.
  pose proof (srcn_succ s out fr len SR ltac:(lia)) as SR1.

  ustep 0xa9c90. ustep 0xa9c90.
  pose proof (src_acc1B RT AF X Σ s _ (out + 1) (from_succ fr) (len - 1) HS HSg (AM _ MU WM) SR1 ltac:(lia) ltac:(lia)) as ACC. rewrite ffromB_succ, Efr in ACC.
  sh_reg 28 ACC RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 7 0xa9898.
  pose proof (out_acc1B RT AF X Σ _ (out + 1) OLV HSg (AM _ MU WM) ltac:(lia)) as ACC. rewrite Eout in ACC.
  sh_reg 30 ACC RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM OBT1 SR1 (from_succ fr) (arr_set ob out v0) (out + 1) (len - 1) (ffromB X fr0 + i + 1) RD RV0. cp_ld RD RV0.
  sh_br OK BB 29 0xa98ac.
  set (v1 := fval (is_window s) (arr_set ob out v0) (from_succ fr)) in *.
  zs. cp_st OUT LOB (arr_set ob out v0) (out + 1) v1 RV0.
  pose proof (obt_step _ _ v1 OBT1 ltac:(rewrite arr_len_set; lia) RV0) as OBT2.
  pose proof (srcn_succ s (out + 1) (from_succ fr) (len - 1) SR1 ltac:(lia)) as SR2.

  ustep 0xa9c90. zs. ustep 0xa9c90. zs.
  pose proof (src_acc1B RT AF X Σ s _ (out + 1 + 1) (from_succ (from_succ fr)) (len - 1 - 1) HS HSg (AM _ MU WM) SR2 ltac:(lia) ltac:(lia)) as ACC. rewrite !ffromB_succ, Efr in ACC.
  sh_reg 11 ACC RS OK BB. clear ACC.
  sh_load RS. sh_br OK BB 7 0xa98d4.
  zs.
  pose proof (out_acc1B RT AF X Σ _ (out + 1 + 1) OLV HSg (AM _ MU WM) ltac:(lia)) as ACC. rewrite Eout in ACC.
  sh_reg 5 ACC RS OK BB. clear ACC.
  sh_load RS.
  cp_rd HS OUT Gwin MU WM OBT2 SR2 (from_succ (from_succ fr)) (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) (len - 1 - 1) (ffromB X fr0 + i + 2) RD RV1. cp_ld RD RV1.
  sh_br OK BB 7 0xa98ec.
  set (v2 := fval (is_window s) (arr_set (arr_set ob out v0) (out + 1) v1) (from_succ (from_succ fr))) in *.
  cp_st OUT LOB (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2 RV1.
  pose proof (obt_step _ _ v2 OBT2 ltac:(rewrite !arr_len_set; lia) RV1) as OBT3.
  pose proof (srcn_succ s (out + 1 + 1) (from_succ (from_succ fr)) (len - 1 - 1) SR2 ltac:(lia)) as SR3.
  replace (len - 1 - 1 - 1) with (len - 3) in SR3 by lia.
  set (ob3 := arr_set (arr_set (arr_set ob out v0) (out + 1) v1) (out + 1 + 1) v2) in *.
  assert (EobF3 : obF = cblit (is_window s) (from_succ (from_succ (from_succ fr))) ob3 (out + 1 + 1 + 1) (Z.to_nat (len - 3))).
  { subst obF ob3 v0 v1 v2. replace (Z.to_nat len) with (S (S (S (Z.to_nat (len - 3))))) by lia. reflexivity. }
  assert (Lob3 : arr_len ob3 = Z.of_nat (length (ix_rest0 X))) by (subst ob3; rewrite !arr_len_set; exact Lob).
  assert (Efr3 : ffromB X (from_succ (from_succ (from_succ fr))) = ffromB X fr0 + (i + 3)) by (rewrite !ffromB_succ; lia).
  clearbody ob3. clear HOBT OBT1 OBT2 SR SR1 SR2 EobF RV RV0 RV1.

  zs. rewrite ?ZG_dkit.bv_swrap32_id by lia. zs. zs. br_cases K.
  -
    eapply evt_eq; [| eapply (IH fr0 out0 (i + 3) (from_succ (from_succ (from_succ fr))) ob3 (out + 1 + 1 + 1) (len - 3));
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact EobF3 | exact OBT3 | exact SR3 | exact Efr3 | exact Lob3
            | exact OUT | assumption | lia] ].
    eapply FFCC_intro; ffregB.
  -
    zs. zs. zs.
    eapply evt_eq; [| eapply (ffB_w3t (from_succ (from_succ (from_succ fr))) ob3 (out + 1 + 1 + 1) (len - 3));
      first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact EobF3 | exact OBT3 | intros _; exact SR3 | exact Lob3
            | exact OUT | assumption | lia] ].
    unfold PB_FF_W3T. eapply FFCC_intro; ffregB.
Qed.

Lemma ffB_w3eA : forall fr ob out len hold bits fin obF outF (x5 x7 x10 x11 x14 x19 x28 x29 x30 : word) (me m : mem),
  CPSB X s -> IΣ RT X Σ -> ART RT Σ me -> iwin bsegs me (ix_L X) s -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c ob out m -> mem_inv bsegs m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 0 <= len -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> (1 <= len -> srcn s out fr len) ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt bsegs (w3_postB X s c r F fc hold bits fin obF outF me)
    (FFCC X s c r F fc fin hold bits 0xa9820 x5 (wz (il_NO (ix_L X) + out)) x7 x10 x11 x14 (wz len) x19 (wz (ffromB X fr)) x28 x29 x30 m).
Proof.
  intros fr ob out len hold bits fin obF outF x5 x7 x10 x11 x14 x19 x28 x29 x30 me m HS HSg HA Gwin MU WM OUT MI Ho Hol Hlen Lob HOBT SRn Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_openk XO.
  unfold FFCC in *. unfold ff_spB in *.
  zs. zs. br_cases K.
  -
    eapply evt_eq; [| eapply (ffB_w3t fr ob out len); first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact OUT | exact EobF | exact HOBT | exact SRn | exact Lob | assumption | lia] ].
    unfold PB_FF_W3T. eapply FFCC_intro; ffregB.
  - uwalk 0xa9840 0xa9c90.
    eapply evt_eq; [| eapply (ffB_w3l (Z.to_nat len) fr out 0 fr ob out len); first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact OUT | exact EobF | exact HOBT | exact (SRn ltac:(lia)) | exact Lob | assumption | lia] ].
    eapply FFCC_intro; ffregB.
Qed.

Lemma ffB_w3eB : forall fr ob out len hold bits fin obF outF (x5 x7 x10 x11 x14 x19 x28 x29 x30 : word) (me m : mem),
  CPSB X s -> IΣ RT X Σ -> ART RT Σ me -> iwin bsegs me (ix_L X) s -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c ob out m -> mem_inv bsegs m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 0 <= len -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> (1 <= len -> srcn s out fr len) ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt bsegs (w3_postB X s c r F fc hold bits fin obF outF me)
    (FFCC X s c r F fc fin hold bits 0xa9834 x5 (wz (il_NO (ix_L X) + out)) x7 x10 x11 x14 (wz len) x19 (wz (ffromB X fr)) x28 x29 x30 m).
Proof.
  intros fr ob out len hold bits fin obF outF x5 x7 x10 x11 x14 x19 x28 x29 x30 me m HS HSg HA Gwin MU WM OUT MI Ho Hol Hlen Lob HOBT SRn Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_openk XO.
  unfold FFCC in *. unfold ff_spB in *.
  zs. zs. br_cases K.
  -
    eapply evt_eq; [| eapply (ffB_w3t fr ob out len); first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact OUT | exact EobF | exact HOBT | exact SRn | exact Lob | assumption | lia] ].
    unfold PB_FF_W3T. eapply FFCC_intro; ffregB.
  - uwalk 0xa9840 0xa9c90.
    eapply evt_eq; [| eapply (ffB_w3l (Z.to_nat len) fr out 0 fr ob out len); first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact OUT | exact EobF | exact HOBT | exact (SRn ltac:(lia)) | exact Lob | assumption | lia] ].
    eapply FFCC_intro; ffregB.
Qed.

Lemma ffB_w3eC : forall fr ob out len hold bits fin obF outF (x5 x7 x10 x11 x14 x19 x28 x29 x30 : word) (me m : mem),
  CPSB X s -> IΣ RT X Σ -> ART RT Σ me -> iwin bsegs me (ix_L X) s -> munch (ffWlB X) me m -> wmono bsegs me m ->
  FOUTB X c ob out m -> mem_inv bsegs m ->
  0 <= out -> out + len <= Z.of_nat (length (ix_rest0 X)) -> 0 <= len -> arr_len ob = Z.of_nat (length (ix_rest0 X)) ->
  OBT ob out -> (1 <= len -> srcn s out fr len) ->
  0 <= hold < 2^64 -> 0 <= bits < 2^64 -> 0 <= fin <= arr_len (ix_input X) ->
  obF = cblit (is_window s) fr ob out (Z.to_nat len) -> outF = out + len ->
  evt bsegs (w3_postB X s c r F fc hold bits fin obF outF me)
    (FFCC X s c r F fc fin hold bits 0xa9a58 x5 (wz (il_NO (ix_L X) + out)) x7 x10 x11 x14 (wz len) x19 (wz (ffromB X fr)) x28 x29 x30 m).
Proof.
  intros fr ob out len hold bits fin obF outF x5 x7 x10 x11 x14 x19 x28 x29 x30 me m HS HSg HA Gwin MU WM OUT MI Ho Hol Hlen Lob HOBT SRn Rh Rb Rfin EobF EoutF.
  pose proof HS as (XO & Whas & Wlen & Bwin & R31 & Cwb). ix_openk XO.
  unfold FFCC in *. unfold ff_spB in *.
  zs. zs. br_cases K.
  -
    eapply evt_eq; [| eapply (ffB_w3t fr ob out len); first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact OUT | exact EobF | exact HOBT | exact SRn | exact Lob | assumption | lia] ].
    unfold PB_FF_W3T. eapply FFCC_intro; ffregB.
  - uwalk 0xa9840 0xa9c90.
    eapply evt_eq; [| eapply (ffB_w3l (Z.to_nat len) fr out 0 fr ob out len); first [exact HS | exact HSg | exact HA | exact Gwin | exact MU | exact WM | exact OUT | exact EobF | exact HOBT | exact (SRn ltac:(lia)) | exact Lob | assumption | lia] ].
    eapply FFCC_intro; ffregB.
Qed.
End W3.
End RTS2.
