(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zl_dparams.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 154 of its 165 lines of code are new or changed and 452 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_ParLv2.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: faster proof: file-local tactics clear the block-separation disjunctions, or keep only those the goal names, before each arithmetic call; the tactic bodies they reorder or prune are copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Tac.v lines 810-818 (zt_ins), projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/ZBridge.v line 82 (flia), projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/StoreFast.v line 289 (tslia) and projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dkit.v line 360 (zs) at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate FillWinModel RefDeflateInitLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA ZG_dinit_kit Z_slowA_defs Z_slowA_pass.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import D_rlkit Zg_dresetGA ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDPA Require Import DPA_Slide.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_ParModel DAA_ParDefs DAA_ParStmt DAA_ParKit DAA_ParLv1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.

(** the hash half of the level change (level 0 with matches) *)
Definition dp_preA (X : deflate_state) : deflate_state :=
  if (ds_level X =? 0) && negb (ds_matches X =? 0) then set_matches (if ds_matches X =? 1 then slide_hash X else clear_hash X) 0 else X.

(** the registers at CLEAR_HASH, 0x8d4b4: s3 = &matches, s7 its shadow byte *)
Definition parC (L : dlay) (sp : Z) (gp tp : word) (s10 s11 : word) (lv strat : Z)
    (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x24 x25 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -96)) gp tp x5 x6 x7 (wz (s + 200)) (wz s) x10 (wz lv) (wz strat) x13 x14 x15 x16 x17
      (wz (s + 196)) (wz (s + 5928)) (wz SHB) (wz (Z.shiftr (s + 200) 3 + SHB)) (wz (Z.shiftr (s + 196) 3 + SHB))
      (wz (Z.shiftr (s + 5928) 3 + SHB)) x24 x25 s10 s11 x28 x29 x30 x31.

Local Ltac sp_lin :=
  lazymatch goal with
  | |- context [Z.shiftl _ _] => fail
  | |- context [bv_swrap _ _] => fail
  | _ => idtac
  end.
Local Ltac flia ::= first [ assumption | sp_lin; first [ lia | slim; lia ] ].
Local Ltac zt_ins Wq A sT k kfail ::=
  lazymatch goal with
  | I : zins Wq A sT |- _ => k I
  | _ : znot (zins Wq A sT) |- _ => kfail
  | _ => let I := fresh "zhI" in
         tryif assert (I : zins Wq A sT) by (unfold zins; first [ cbn [inside]; simpl_sizes; slia | lia | simpl_sizes; slia ])
         then (zh_settle I; k I)
         else (let N := fresh "zhN" in assert (N : znot (zins Wq A sT)) by exact I; zh_settle N; kfail)
  end.
(* the side goals of the 32-bit sign and zero extensions hold without the disjunctive separation facts of the blocks *)
Local Ltac lia_nd := (repeat match goal with H : _ \/ _ |- _ => clear H end); lia.
Local Ltac zs ::= zstep; try (fix_litstore; mem_after_store_opt); rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia_nd.
(* a separation goal between two blocks of the layout needs at most the separation facts that name those blocks *)
Local Ltac lia_rel :=
  (repeat match goal with
   | L0 : dlay, H : _ \/ _ |- ?G =>
       match type of H with
       | context [?f L0] => lazymatch G with context [f L0] => fail | _ => clear H end
       end
   end); lia.
Local Ltac lia_sep := first [ lia_rel | sf_unhide; lia_rel ].
Local Ltac tslia ::= first [ exact I | lia_sep | split; [ lia_sep | exact I ] ].
Section LV2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Variables (Σ : rts RT) (L : dlay) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVP L rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9).

(** the epilogue with Z_OK and the state [X'] *)
Definition EPZ (Q : machine_state -> Prop) (mb : mem) (j0 : list byte) (F : bvmap 5 word) (fc : fcsr0) (X' : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word) (m' : mem)
         (zq1 zq2 zq3 : list byte) (zqv : word),
    WI mb X' m' zq1 zq2 zq3 zqv j0 ->
    evt asegs Q (MS (parE sp gp tp s10 s11 0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31)
                    F (wz PA_EPI) fc None m' (seg_rom asegs)).

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRP', FRP in FRL.

Lemma lvA_test : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) (j0 : list byte) (lv strat : Z)
    (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv j0 -> 0 <= lv <= 9 -> 0 <= strat <= 4 -> 0 <= ds_level X <= 9 -> 0 <= ds_matches X < 2^31 ->
  ro_cells asegs m 0xc5dc0 LIBC_configuration_table -> zsh asegs m 810432 20 ->
  (ds_level X <> lv -> ds_level X = 0 -> ds_matches X <> 0 ->
     ds_w_size X = 32768 /\ ds_hash_size X = 32768
     /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_head X) i < 65536)
     /\ (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev X) i < 65536)) ->
  (ds_level X = lv -> EPZ Q mb j0 F fc (set_strategy X strat)) ->
  (ds_level X <> lv -> EPZ Q mb j0 F fc (set_strategy (tbl0_stC (dp_preA X) lv) strat)) ->
  (ds_level X <> lv -> ds_level X = 0 -> ds_matches X <> 0 -> ds_matches X <> 1 ->
     forall (y1 y5 y6 y7 y10 y13 y14 y15 y16 y17 y24 y25 y28 y29 y30 y31 : word),
     evt asegs Q (MS (parC L sp gp tp s10 s11 lv strat y1 y5 y6 y7 y10 y13 y14 y15 y16 y17 y24 y25 y28 y29 y30 y31) F (wz PA_CLR) fc None m (seg_rom asegs))) ->
  evt asegs Q (MS (parR L sp gp tp s10 s11 lv strat x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x28 x29 x30 x31) F (wz PA_LV) fc None m (seg_rom asegs)).
Proof using AF AXF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W RL9 RS4 RLX RMX CFG ZT HF KEQ KNE KCLR. pose proof W as W0. winv_intro W.
  unfold EPZ in KEQ, KNE. unfold parR, parC, PA_LV, PA_CLR in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof BEL as BEL'. below_openA BEL'.
  destruct (la_s _ _ LAY) as (_ & _ & _ & HAs). destruct (la_p _ _ LAY) as (_ & _ & _ & HAp). destruct (la_h _ _ LAY) as (_ & _ & _ & HAh).
  cbn [di_top haI] in HAs, HAp, HAh. unfold ZA_SEGTOP in HAs, HAp, HAh.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (EU96 : bv_unsigned (wz (sp + -96)) = sp + -96) by (apply unsigned_lit; lia).
  assert (RLX' : - 2^31 <= ds_level X < 2^31) by lia. assert (RMX' : - 2^31 <= ds_matches X < 2^31) by lia.
  pose proof (cfgA_row_tbl m lv CFG RL9) as ROW.
  pose proof ST as ST0. open_DST ST. open_A GA. open_D GD.
  zstep. zstep. sl. zs.
  zstep. if_cases KLE; zify_cond KLE; rewrite ?signed_wz, ?unsigned_lit in KLE by lia.
  - (* the same level: only the strategy *)
    eapply (lvA_strat RT AF Σ L inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LO LOS SPH LAY BEL IO LV LOW Q mb X j0 strat);
      [exact AM| exact W0| exact RS4| exact (KEQ ltac:(lia))].
  - assert (NL : ds_level X <> lv) by lia. specialize (KNE NL). specialize (KCLR NL).
    zstep. if_cases KL0; zify_cond KL0; rewrite ?signed_wz, ?unsigned_lit in KL0 by lia.
    + (* the old level is not 0 *)
      assert (EP : dp_preA X = X) by (unfold dp_preA; replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
      rewrite EP in KNE.
      eapply (lvA_tbl RT AF AXF Σ L inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LO LOS SPH LAY BEL IO LV LOW Q mb X j0 lv strat);
        [exact AM| exact W0| exact RL9| exact RS4| exact ROW| exact ZT| exact KNE].
    + (* the old level is 0 *)
      assert (L0 : ds_level X = 0) by lia. specialize (KCLR L0).
      zstep. zstep. zstep. zstep. zstep. zstep. sl. zs.
      zstep. if_cases KM0; zify_cond KM0; rewrite ?signed_wz, ?unsigned_lit in KM0 by lia.
      * (* matches = 0 *)
        assert (EP : dp_preA X = X) by (unfold dp_preA; replace (ds_matches X =? 0) with true by (symmetry; apply Z.eqb_eq; lia); rewrite Bool.andb_false_r; reflexivity).
        rewrite EP in KNE.
        eapply (lvA_tbl RT AF AXF Σ L inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LO LOS SPH LAY BEL IO LV LOW Q mb X j0 lv strat);
          [exact AM| exact W0| exact RL9| exact RS4| exact ROW| exact ZT| exact KNE].
      * assert (M0 : ds_matches X <> 0) by lia. specialize (KCLR M0). destruct (HF NL L0 M0) as (WS & HS & RH & RP).
        zstep. zstep. if_cases KM1; zify_cond KM1; rewrite ?signed_wz, ?unsigned_lit in KM1 by lia.
        -- (* matches > 1: CLEAR_HASH *)
          apply (KCLR ltac:(lia)).
        -- (* matches = 1: slide_hash *)
          assert (EP : dp_preA X = set_matches (slide_hash X) 0).
          { unfold dp_preA. replace (ds_level X =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
            replace (ds_matches X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
            replace (ds_matches X =? 1) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity. }
          rewrite EP in KNE.
          pose proof (AM m MU WM) as ARTm.
          unfold slow_W in MU, AM.
          pose proof (la_Sp _ _ LAY) as QSp. pose proof (la_Sh _ _ LAY) as QSh. unfold apart in QSp, QSh.
          pose proof (io_op _ _ _ _ _ _ IO) as QOp. pose proof (io_oh _ _ _ _ _ _ IO) as QOh. unfold apart in QOp, QOh.
          (* 1.4: slide_hash's footprint gains s->slid (S + 5960, A2's slide_hash_postA), so the state block
             apart from the stream and from the output too *)
          pose proof (la_Ss _ _ LAY) as QSs. pose proof (io_os _ _ _ _ _ _ IO) as QOs. unfold apart in QSs, QOs.
          pose proof (io_no _ _ _ _ _ _ IO) as NO0.
          pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4. pose proof (la_zS _ _ LAY) as Z6.
          unfold sh_apart in Z1, Z3, Z4, Z6.
          clear GA GD. pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. pose proof (P.Z_slow_kit.box _ FRL) as BFR.
          pose proof (P.Z_slow_kit.box _ ZSH) as BZSH. clear ZS OUT FRL ZSH CFG.
          zstep. zstep. zstep. zstep.
          eapply evt_cut; [eapply (slide_hash_specA RT AF Σ L X lo)|].
          1:{ exact ST0. } 1:{ assumption. } 1:{ exact (af_client_consts RT AF Σ m ARTm). } 1:{ exact ARTm. } 1:{ exact LOW. } 1:{ exact LV. }
          1:{ rewrite EU96. exact STK. } 1:{ rewrite EU96. unfold ZA_SLIDE_STACK. lia. } 1:{ rewrite EU96. unfold USTACK_TOP. lia. }
          1:{ exact WS. } 1:{ exact HS. } 1:{ exact RH. } 1:{ exact RP. } 1:{ reflexivity. }
          intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MUc & WMc & MI2 & STK2 & ST2).
          rewrite EU96 in MUc, STK2.
          (* 1.4: the return address moved (1.3.1 578992; 1.4 582108), so take it from the goal *)
          match goal with |- context [ret_pc ?x] => replace (ret_pc x) with x by (apply bv_eq; vm_compute; reflexivity) end.
          destruct BZS as [ZS]. destruct BOUT as [OUT]. destruct BFR as [FRL]. destruct BZSH as [ZSH].
          assert (ZS2 : rw_cells asegs m2 (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)).
          { pose proof (rw_cells_bound asegs m _ _ ZS) as ZB. apply (rw_cells_agree asegs m m2 _ _ ZS). revert ZB.
            unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. intros ZB.
            eapply agree_iv_munch; [exact MUc| lia| lia| cbn [disjoint_from]; lia]. }
          assert (OUT2 : dout asegs m2 L rest0 (ds_strm X)).
          { eapply dout_agree; [exact OUT| exact (P.Z_slow_kit.unbox _ ROOM)|]. eapply agree_iv_munch; [exact MUc| lia| lia| cbn [disjoint_from]; lia]. }
          assert (FRL2 : rw_cells asegs m2 (sp + -96) [CB 8 j0; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra0]).
          { apply (rw_cells_agree asegs m m2 _ _ FRL). cbn [cells_size csize Nat.add].
            eapply agree_iv_munch; [exact MUc| lia| lia| cbn [disjoint_from]; lia]. }
          assert (ZSH2 : zsh asegs m2 (dl_S L) 14) by (apply (zsh_munch asegs _ m m2 (dl_S L) 14 ZSH MUc); cbn [disjoint_from]; repeat split; first [ exact I | lia_sep ]).
          clear ZS OUT FRL ZSH.
          transport_after_call asegs m m2 MUc WMc.
          zstep.
          assert (W2 : WI mb (slide_hash X) m2 zp1 zp2 zp3 zresv j0).
          { split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact STK2|]. split; [exact ZSH2|].
            split; [unfold FRP', FRP; exact FRL2|]. split; [exact ST2|]. split; [exact ZS2|]. split; [exact OUT2| exact ROOM]. }
          assert (ART2 : ART RT Σ m2) by (apply AM; assumption).
          assert (ZT2 : zsh asegs m2 810432 20).
          { apply (zsh_of_acc m2 810432 20); [reflexivity| lia| cbn; lia|]. change (8 * Z.of_nat 20) with 160.
            apply (af_acc_static RT AF Σ m2 810432 160 ART2); [lia|]. intros i Hi. split; [apply client_static_intro; lia| lia]. }
          (* 1.4: slide_hash's arm restores a2 from s8 and jumps to the join (0x8e328), past CLEAR_HASH's
             s->slid store: [lvA_zj], not [lvA_zm] *)
          zstep. zstep.
          eapply (lvA_zj RT AF AXF Σ L inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LO LOS SPH LAY BEL IO LV LOW Q mb (slide_hash X) j0 lv strat);
            [exact AM| exact W2| exact RL9| exact RS4| assumption| exact ZT2| exact KNE].
Qed.
End LV2.
