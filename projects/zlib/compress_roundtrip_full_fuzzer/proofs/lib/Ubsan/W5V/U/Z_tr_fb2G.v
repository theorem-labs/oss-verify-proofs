(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_fb2G — U G copy of                  at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_fb2G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                   md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_fb2G.v, source md5                                  *)
(* reloc-w5rtu ea6c3155578ba5ee226c86f98fdecee7 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_cb4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_cb5G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_windupG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_initG. (*        gfix4:
  init_block_specGU *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.TreesTab ubsan_halts.Z.CompressModel ubsan_halts.Z.RefFlushBlk13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition tfb_ssite_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last len bufp : Z) (PB : arr) (PD BB BV : Z)
    (ra gp tp t0 t1 t2 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3 a4 a5 wbb m',
    ms' = MS (utfRG L sp last len bufp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x564)%Z)) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_ssiteG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last len bufp : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  0 <= last <= 1 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 4 * LB) ->
  evt usegs (tfb_ssite_postG L WS HS LB s sp last len bufp (sbF_PB PB PD BB BV (2 + last) 3) (sbF_PD PD BV 3) (sbF_BB BB BV (2 + last) 3) (sbF_BV BV 3)
                ra gp tp t0 t1 t2 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (utfRG L sp last len bufp ra gp tp t0 t1 t2 a0 (wz BV) a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x38c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HBB MI LAY Rl RBV RPD ROOM. unfold utfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  zs2. zs2. zs2. replace (last + 2 <? last) with false by (symmetry; apply Z.ltb_ge; lia). reg_as (last + 2) (2 + last).
  zstep. br_cases K.
  - (* [comment removed for export] *)
    ustep TF_TRAPG. zs2. ustep TF_TRAPG. zs. zs. zs. sb_or w LO BB (rewrite lo16_sx16; exact HBB).
    zstep. zs2. zstep.
    apply evt_done. unfold tfb_ssite_postG, utfRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 3) BV)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend| exact LO].
  - (* [comment removed for export] *)
    ustep TF_TRAPG. zs2. ustep TF_TRAPG. zs2. zs2.
    rewrite (Z.mod_small (2 + last) 65536) by lia.
    zs2. zs2. shl_g0. ustep TF_TRAPG.
    zs. zs. zs. zs. zs. sb_or w LO BB (rewrite lo16_sx16; exact HBB).
    zs. zs. zstep. zs.
    uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x3f8)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x3f8)%Z).
    pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (2 + last)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
    uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x42c)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x42c)%Z).
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (2 + last)) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (2 + last))) 8)) ltac:(apply hi8_lo16; exact LO).
    uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x450)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x450)%Z).
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (2 + last) (16 - BV) ltac:(lia)) as RSH.
    zs2. zstep. zstep. br_true. zstep. reg_as (BV + -13) (BV + 3 - 16).
    apply evt_done. unfold tfb_ssite_postG, utfRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 3) BV)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend| apply lo16_unsigned_wz].
Qed.

(* [comment removed for export] *)
Lemma send_bits_flatG : forall X V l, send_bits X V l = upd4 X (sbF_PB (ds_pending_buf X) (ds_pending X) (ds_bi_buf X) (ds_bi_valid X) V l) (sbF_PD (ds_pending X) (ds_bi_valid X) l)
                                                        (sbF_BB (ds_bi_buf X) (ds_bi_valid X) V l) (sbF_BV (ds_bi_valid X) l).
Proof. intros. rewrite <- (upd4_self X) at 1. apply send_bits_sbF. Qed.

Lemma BINV_init_blockG : forall P Y, BINV P Y -> BINV P (init_block Y).
Proof. intros P Y H. eapply BINV_bits4; [|exact H]. apply (k_init_block _ _ _ keeps_bits4 eq_refl). Qed.
Lemma strm_init_blockG : forall Y, ds_strm (init_block Y) = ds_strm Y.
Proof. intros. apply (k_init_block _ _ _ keeps_strm eq_refl). Qed.

(* [comment removed for export] *)
Lemma tfb_arm_staticG : forall (L : dlay) (WS HS LB : Z) (X Rfin : deflate_state) (c : cstrm) (last len bufp lo : Z) (m0 : mem)
    (ra0 s0o s1o s2o s3o s4o s5o s6o sp : word)
    (ra gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DSTG m L X -> dszG X WS HS LB -> dzs m L c -> ds_strm X = c -> mem_inv usegs m ->
  munch (tfWG L LB lo sp) m0 m -> wmono usegs m0 m ->
  rw_cells usegs m (bv_unsigned sp + -64) (tf_frameG ra0 s0o s1o s2o s3o s4o s5o s6o) ->
  stk usegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - Z_TRFB_STACK -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  BINV (4 * LB) X -> RefFlushBlk13.stat_ok (4 * LB) last X ->
  RefFlushBlk13.post_ok (4 * LB) last (compress_block (send_bits X (2 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl) ->
  0 <= last <= 1 ->
  Rfin = tfb_fin last (compress_block (send_bits X (2 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl) ->
  evt usegs (tfb_post_genG ra0 sp gp tp s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 F fc L WS HS LB Rfin lo m0)
      (MS (utfRG L sp last len bufp ra gp tp t0 t1 t2 a0 (wz (ds_bi_valid X)) a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x38c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ST SZ DZ ESTRM MI MU WM FR STK LO BEL BI (ROOM & CBOK & Rsn & Rlb) (BIY & ROOMY) Rl ER.
  pose proof SZ as (SZw & SZh & SZl).
  unfold Z_TRFB_STACK in LO. pose proof BI as (RBV & RBB & RPD).
  pose proof BEL as BEL0. below_openG BEL0.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; pose proof (bv_unsigned_in_range 64 sp); unfold bv_modulus in *; lia).
  pose proof (munch_refl (WemG L LB) m) as MUw. pose proof (wmono_refl usegs m) as WMw.
  pose proof (dlayR_of _ _ _ _ _ _ ST SZ) as LAYR. pose proof (proj2 LAYR) as GRNG0. (*        gfix4: dlayR from the record and SZ (r8 fb2G l.213) *)
  open_DSTG ST. pose proof (lng_pend _ LENS) as LNP.
  pose proof (EMG_of_groups LB _ _ _ GA GD Gpend LNP SZl) as EMH.
  unfold sb_room, Buf_size in ROOM.
  call (tfb_ssiteG L WS HS LB X sp last len bufp (ds_pending_buf X) (ds_pending X) (ds_bi_buf X) (ds_bi_valid X) (wz (ds_bi_buf X))).
  1:{ exact EMH. } 1:{ apply lo16_unsigned_wz. } 1:{ exact MI. } 1:{ exact LAYR. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ lia. } 1:{ intros; apply ROOM; lia. }
  match goal with H : EMG LB ?mm _ _ _ _ _ _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof H as EMf end.
  match goal with HB : bv_unsigned ?wb mod _ = ?bb mod _ |- _ => lazymatch type of EMf with EMG LB _ _ _ _ _ wb _ =>
    destruct (EMG_to_groups _ _ _ _ _ _ _ _ bb _ EMf (le2_wz_mod _ _ HB) eq_refl SZl) as (HA & HD & HP) end end.
  clear GA GD Gpend EMH. tr_groupsG MUw WMw. clear MUw WMw.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST1 : DSTG mm L (send_bits X (2 + last) 3) /\ dszG (send_bits X (2 + last) 3) WS HS LB) by
      (rewrite send_bits_flatG; cb_closeG HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY GEO SZ) end.
  destruct ST1 as [ST1 SZ1]. (*        gfix4: today's ST1 / SZ1 (r8 fb2G l.226-229) *)
  clear HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead EMf.
  unfold utfRG. do 6 zs2. name_memG m1.
  pose proof (munch_refl (tfWzG L LB lo sp) m1) as MUz. pose proof (wmono_refl usegs m1) as WMz.
  call (compress_block_specG L WS HS LB (send_bits X (2 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl Z_STATIC_LTREE Z_STATIC_DTREE lo).
  1:{ exact ST1. } 1:{ exact SZ1. } 1:{ eassumption. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
  1:{ eapply ct_readable_ro; [apply rod_static_ltree| lia]. } 1:{ eapply ct_readable_ro; [apply rod_static_dtree| lia]. }
  1:{ unfold Z_STATIC_LTREE; lia. } 1:{ unfold Z_STATIC_LTREE; lia. } 1:{ unfold Z_STATIC_DTREE; lia. } 1:{ unfold Z_STATIC_DTREE; lia. }
  1:{ reflexivity. } 1:{ reflexivity. }
  1:{ intros i _. pose proof (TreesTab.static_ltree_fc_bound i). lia. } 1:{ intros i _. pose proof (TreesTab.static_dtree_fc_bound i). lia. }
  1:{ exact CBOK. } 1:{ rewrite send_bits_flatG, upd4_lit_bufsizeG. lia. } 1:{ rewrite send_bits_flatG, upd4_sym_nextG. lia. } 1:{ rewrite send_bits_flatG, upd4_sym_nextG. lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  tr_groupsG MUz WMz. clear MUz WMz ST1 SZ1. name_memG m2.
  remember (compress_block (send_bits X (2 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl) as Y eqn:EY.
  assert (ESY : ds_strm Y = c).
  { rewrite EY, (k_compress_block _ _ _ keeps_strm eq_refl), (k_send_bits _ _ _ keeps_strm eq_refl). exact ESTRM. }
  zs2. zs2.
  pose proof (munch_refl (tfWzG L LB lo sp) m2) as MUz. pose proof (wmono_refl usegs m2) as WMz.
  (*        gfix4: init_block at every geometry = Z_tr_initG.init_block_specGU (       , the world's; r8 fb2G l.243) *)
  call (init_block_specGU L WS HS LB Y).
  1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ reflexivity. }
  tr_groupsG MUz WMz. clear MUz WMz. rewrite ESP in *.
  zstep. name_memG m3.
  br_cases_s K.
  - eapply (tfb_finishG L WS HS LB (init_block Y) Rfin c last lo TF_FINWG m0).
    1:{ eassumption. } 1:{ eassumption. } 1:{ exact DZ. } 1:{ rewrite strm_init_blockG; exact ESY. } 1:{ eassumption. } 1:{ exact LAYR. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact FR. } 1:{ eassumption. }
    1:{ lia. } 1:{ exact BEL. } 1:{ apply BINV_init_blockG; exact BIY. } 1:{ exact ROOMY. } 1:{ exact ER. } 1:{ lia. }
  - zs2. eapply (tfb_finishG L WS HS LB (init_block Y) Rfin c last lo TF_FIN0G m0).
    1:{ eassumption. } 1:{ eassumption. } 1:{ exact DZ. } 1:{ rewrite strm_init_blockG; exact ESY. } 1:{ eassumption. } 1:{ exact LAYR. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact FR. } 1:{ eassumption. }
    1:{ lia. } 1:{ exact BEL. } 1:{ apply BINV_init_blockG; exact BIY. } 1:{ exact ROOMY. } 1:{ exact ER. } 1:{ lia. }
Qed.
