(*           EDITS (A_irF handed over by                 , ONE writer; base v5b         ):     speed, proof only *)
(*           EDITS (            ):      speed, proof only: the reset tail (ir_tail / rk_stores) one step per sentence per goal, the cell facts its stores do not touch hidden across them and re-carried once (retr1); the 13 saves one per sentence; the post facts one per sentence; nshz_al side goals given directly; then          's     speed (       handback, the header line above): shadow facts hidden across the store runs that do not read them and carried once (retr8), the fr_ok spills over a fresh frame-only munch / wmono pair, a shadow re-read before the second state load, three Qed cuts into Section lemmas (airA_joinT, the reset tail walked once after the wrap paths join; airA_tailM; airA_okB), two continuation folds (airA_tailK, airA_frK) *)
(* pc-inflate (ASan inflate API ring,           item 2): the walks of DUA/Zi/A_irStmt's statements, inflateReset on the
   dsl ASan image in the footprint form.
   zlib 1.4 (                 ): re-walked on the 1.4 image ([a1115] .. [a1115],                                 ).
   Four lemmas:
   - airA_tail_ok: from [a1115] (wrap := reqwrap) to the return, the part every path shares (the three window
     counters, the second inflateStateCheck, the inlined inflateResetKeep with its memset);
   - airA_ok: nothing freed: the head (frame, inflateStateCheck, the wbits / reqbits test, the window test and
     wbits := reqbits when they differ), then the tail;
   - airA_fr_ok: the head to the zfree hook's entry;
   - airA_zf_ok: from the hook's return: window := NULL, wbits := reqbits, then the tail. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (*            addr! in airA_joinT's statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitF A_rkKitA A_irkStmt A_irStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.

(** [sh_back E X B a k]: the inverse of sh_atx, everywhere: X + k back to the shadow address of [a] *)
Local Ltac sh_back E X B a k :=
  try (replace (X + k) with (Z.shiftr a 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia])).

(** the reset tail from [a1115] (both wrap paths join there): the mode store (its shadow address precomputed in s3),
    A_rkKitA's last .. back stores, then mv a0,a2, the 13 restores and the return. Arguments as A_irkF's irk_tail. *)
Local Ltac ir_tail E X Z0 HM HT HV FR ST b sp :=
  (* lb shadow(S + 8) via s3 ; bnez ; lui ; add a0,s0,12 ; addi ; sw -> mode *)
  sh_rd Z0 1; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep; zstep; zstep;
  unhide HM; unhide HT; unhide HV; zstep;
  rk_stores E X Z0 b;
  hide HM; hide HT; hide HV;
  (* mv a0,a2 ; the 13 restores ; add sp,sp,144 ; ret *)
  zstep; do 14 zstep; release_frame FR ST sp; zstep;
  apply evtF_done.

(*                speed, proof only (            ): zstep re-proves, on EVERY store, the disjointness of every visible
   rw_cells fact from the store (Lib/Tac transport_chunks). A run of stores hides the cell facts it does not touch and
   carries each across the run once afterwards with [retr1], over a munch / wmono pair zstep kept up to date through
   the run (Lib/Frame rw_cells_transport). *)
Local Ltac retr1 H MU WM :=
  unfold id in H;
  lazymatch type of MU with munch ?W ?m0 ?m1 =>
  lazymatch type of H with
  | rw_cells ?segs m0 ?A ?cs =>
      let H' := fresh "H" in
      pose proof (rw_cells_transport segs W m0 m1 A cs H MU WM
                    ltac:(cbn [disjoint_from cells_size csize Nat.add length]; repeat split; try exact I; lia)) as H';
      clear H; rename H' into H
  end end.

(*               speed, proof only: [retr8] is retr1 for a u8ro (shadow) fact, over Lib/Arr u8ro_transport. A store
   carries every visible u8ro fact through transport_chunks' general path, whose simpl_arr_sizes is a `rewrite .. in *`
   over the whole context (A_irF tail profile: 3 x 0.24 s of a 1.41 s store); a run of stores that does not read a
   shadow fact hides it and carries it once with retr8 *)
Local Ltac retr8 H MU WM :=
  unfold id in H;
  lazymatch type of MU with munch ?W ?m0 ?m1 =>
  lazymatch type of H with
  | u8ro ?segs m0 ?A ?bs =>
      let H' := fresh "H" in
      pose proof (u8ro_transport segs W m0 m1 A bs H MU
                    ltac:(rewrite ?repeat_length; cbn [disjoint_from]; repeat split; try exact I; lia)) as H';
      clear H; rename H' into H
  end end.

Section Walk.
Context {rc : runConstT}.

(** [airA_tail]: from [a1115], where every path of inflateReset has wbits = reqbits, to the return. The registers the
    code still reads: a0 = strm, a6 = the mode constant, s0 / s1 / s2 = strm + 64 / 72 / 56, s6 = SHB, s7 / s8 / s9
    their shadow addresses, s11 = S; the frame's first 40 bytes are scratch *)
Definition airA_tail : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (jk : list byte)
         (tin tout msg zah zfh opq dt adl : Z) (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z)
         (rqw rqb wsz whv wnx W : Z)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y17 y19 y20 y21 y26 y28 y29 y30 y31 : word),
    airA_geo sp lo pv S -> airA_fp RNG sp pv S ->
    stk psegs m lo (sp - 144) -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 144) AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG (pv + 40) 16 ->
    rw_cells psegs m (sp - 144) [CB 40 jk; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19;
                                 C8 x18; C8 x9; C8 x8; C8 x1] ->
    airA_cells m pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb rqb wsz whv wnx W ->
    airA_vals tin tout msg zah zfh opq adl mode rqw rqb rqb W ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 144 - AM_STK, sp); (shadow_of (sp - 144 - AM_STK), shadow_of (sp - 144)); (pv + 16, pv + 24);
              (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
              (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168);
              (S + 7160, S + 7168)] m m' ->
       wmono psegs m m' ->
       mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp -> stk_shz0 psegs m' (sp - 144) AM_STK ->
       airA_cells1 m' pv S zah zfh opq adl rqw rqb W ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 144)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 pv) y11 y12 y13 y14 y15 (Z_to_bv 64 A_IR_K) y17
               (Z_to_bv 64 (pv + 56)) y19 y20 y21 (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 64)))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 56))) y26 (Z_to_bv 64 S) y28 y29 y30 y31)
          F (Z_to_bv 64 (A_IR + 0x1b0)) fc None m (seg_rom psegs)).

(*               speed, proof only: airA_tail's continuation premise as ONE constant over its few free variables, so
   zstep's per-store `remember` (which walks every hypothesis, let bodies included) sees a short term instead of the
   whole continuation (         's A_i2Fc profile: a store 4.3 -> 0.9 s with K out of sight). K is folded at intros and
   unfolded once, at the end. Not a statement: airA_tail is unchanged and states K in full. *)
Definition airA_tailK (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (m : mem)
    (zah zfh opq adl rqw rqb W : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y3 y4 : word) : Prop :=
  forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    munch [(sp - 144 - AM_STK, sp); (shadow_of (sp - 144 - AM_STK), shadow_of (sp - 144)); (pv + 16, pv + 24);
           (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
           (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168);
           (S + 7160, S + 7168)] m m' ->
    wmono psegs m m' ->
    mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp -> stk_shz0 psegs m' (sp - 144) AM_STK ->
    airA_cells1 m' pv S zah zfh opq adl rqw rqb W ->
    Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs)).

(**               (Qed split, proof only): the reset tail of airA_tail_ok from the point where both wrap paths meet (after the adler store) to the return, ONE lemma used by both paths (it was walked twice, and airA_tail_ok Qed was 5.2 s u); statement = the        proof state there (src/seg/PrbIrf4.v,                ) with the three registers the paths leave differently generalized (ra, rb, and b2), the proof the original tactics *)
Lemma airA_joinT :
    forall (MSETF : CalleeF6a.asan_memset_run6aF),
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv S : Z),
    forall (Q : machine_state → Prop),
    forall (m : mem),
    forall (jk : list byte),
    forall (tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back rqw rqb wsz whv wnx W : Z),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y17 y19 y20 y21 y26 y28 y29 y30 y31 : word),
    forall (LO : lo + 144 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp - 144 - 4096),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVM : id (0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47)),
    forall (PVA : id (pv + 112 <= lo ∨ sp <= pv)),
    forall (PI : AddrA.img_hi <= pv),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : id (0 <= S ∧ S + 7176 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 7176 <= 2 ^ 47)),
    forall (SST : id (S + 7176 <= lo ∨ sp <= S)),
    forall (SI : AddrA.img_hi <= S),
    forall (SPV : id (pv + 112 <= S ∨ S + 7176 <= pv)),
    forall (LI : AddrA.img_hi <= lo),
    forall (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (RSTK : rng RNG (sp - 144 - 4096) (144 + 4096)),
    forall (RPV : rng RNG pv 112),
    forall (SVP : Z),
    forall (RPVS : rng RNG SVP 14),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (m0 m1 m2 m3 m4 m5 mC : mem),
    forall (MI : mem_inv psegs mC),
    forall (RT : rt_cellsA m),
    forall (SSTK : Z),
    forall (WSR : CalleeF6a.win_shad_rng RNG (pv + 40) 16),
    forall (AW : Callee6a.asan_win m (pv + 40) 16),
    forall (ZA : 0 < zah < 2 ^ 64),
    forall (ZF : 0 < zfh < 2 ^ 64),
    forall (TI0 : 0 <= tin < 2 ^ 64),
    forall (TO0 : 0 <= tout < 2 ^ 64),
    forall (MS0 : 0 <= msg < 2 ^ 64),
    forall (OP0 : 0 <= opq < 2 ^ 64),
    forall (AD0 : 0 <= adl < 2 ^ 64),
    forall (MR : 16180 <= mode <= 16211),
    forall (RQWR : 0 <= rqw < 2 ^ 31),
    forall (RQBR WBR : 0 <= rqb < 2 ^ 31),
    forall (WR : 0 <= W < 2 ^ 64),
    forall (K : airA_tailK Q F fc sp lo pv S m zah zfh opq adl rqw rqb W x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y3 y4),
    forall (GOT : rw_cells psegs mC ShadowA.A_SHGOT [C8 (Z_to_bv 64 AddrA.d___asan_shadow_memory_dynamic_address)]),
    forall (SHV : rw_cells psegs mC AddrA.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)]),
    forall (NSTK : Z.of_nat (nshz (sp - 144 - 4096) 4096) = 512),
    forall (ESTK : shadow_of (sp - 144) = SSTK + 512),
    forall (SKB1 : 2147450880 <= SSTK),
    forall (SKB2 : SSTK + 512 <= 17594333495296),
    forall (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat),
    forall (SHPK : id (SVP + 14 <= SSTK ∨ SSTK + 512 <= SVP)),
    forall (SHSK : id (SVS + 897 <= SSTK ∨ SSTK + 512 <= SVS)),
    forall (ESSTK : SSTK = shadow_of (sp - 144 - 4096)),
    forall (LO0 : 0 <= lo),
    forall (SPR : 0 <= sp <= 2 ^ 47),
    forall (PVR : 0 < pv ∧ pv + 112 <= 2 ^ 47),
    forall (SR : 0 < S ∧ S + 7176 <= 2 ^ 47),
    forall (SPS : 0 <= SVP ∧ SVP + 14 <= sp - 4240),
    forall (SSS : 0 <= SVS ∧ SVS + 897 <= sp - 4240),
    forall (SVPB : 2147450880 <= SVP ∧ SVP + 14 <= 17594333495296),
    forall (SVSB : 2147450880 <= SVS ∧ SVS + 897 <= 17594333495296),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512),
    forall (ESVP : id (SVP = pv ≫ 3 + 2147450880)),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
    forall (m11 : mem),
    forall (MI11 : mem_inv psegs m11),
    forall (FR11 : rw_cells psegs m11 (sp - 144) [CB 40 jk; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (SB1' : rw_cells psegs m11 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 last); C4 (Z_to_bv 64 rqw)]),
    forall (SB2' : rw_cells psegs m11 (S + 24) [C4 (Z_to_bv 64 hd); C4 (Z_to_bv 64 fl); C4 (Z_to_bv 64 dm)]),
    forall (SB3' : rw_cells psegs m11 (S + 48) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 head)]),
    forall (SB4' : rw_cells psegs m11 (S + 96) [C8 (Z_to_bv 64 hold); C4 (Z_to_bv 64 bits)]),
    forall (SB5' : rw_cells psegs m11 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (SB6' : rw_cells psegs m11 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SB7' : rw_cells psegs m11 (S + 7160) [C4 (Z_to_bv 64 sane); C4 (Z_to_bv 64 back)]),
    forall (RQW' : rw_cells psegs m11 (S + 20) [C4 (Z_to_bv 64 rqw)]),
    forall (RQB' : rw_cells psegs m11 (S + 64) [C4 (Z_to_bv 64 rqb); C4 (Z_to_bv 64 rqb); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]),
    forall (WIN' : rw_cells psegs m11 (S + 88) [C8 (Z_to_bv 64 W)]),
    forall (TI' : rw_cells psegs m11 (pv + 16) [C8 (Z_to_bv 64 0)]),
    forall (TL' : rw_cells psegs m11 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq); C4 (Z_to_bv 64 0)]),
    forall (SZP' : u8ro psegs m11 SVP (repeat (Z_to_bv 8 0) 14)),
    forall (SZS' : u8ro psegs m11 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (SZ0' : u8ro psegs m11 SSTK (repeat (Z_to_bv 8 0) 512)),
    forall (ST' : stk psegs m11 lo (sp - 144)),
    forall (HD : rw_cells psegs m11 (pv + 40) [CB 16 (repeat (Z_to_bv 8 0) 16)]),
    forall (MU11 : munch [(sp - 144 - 4096, sp); (SSTK, SSTK + 512); ( pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168)] m m11),
    forall (WM11 : wmono psegs m m11),
    forall (ADW : rw_cells psegs m11 (pv + 96) [C8 (Z_to_bv 64 (if rqw =? 0 then adl else Z.land rqw 1))]),
    forall (ra rb : word),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some u6) TEmpty) (Some b5) TEmpty) (Some u2) (TNode TEmpty (Some (Z_to_bv 64 (SVP + 8))) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some (Z_to_bv 64 (SVS + 1))) TEmpty) (Some ra) (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrA.f_inflateReset + 0x2f4)))) (TNode (TNode (TNode TEmpty (Some b7) TEmpty) (Some (Z_to_bv 64 (S + 8))) (TNode TEmpty (Some (Z_to_bv 64 (SVP + 7))) TEmpty)) (Some u0) (TNode (TNode TEmpty (Some y21) TEmpty) (Some b3) (TNode TEmpty (Some u4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some b6) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some (Z_to_bv 64 (SVP + 9))) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some b2) (TNode TEmpty (Some u3) TEmpty))) (Some (Z_to_bv 64 (sp - 144))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (S + 16))) TEmpty) (Some rb) (TNode TEmpty (Some y26) TEmpty)) (Some u1) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some b4) (TNode TEmpty (Some u5) TEmpty))))) F (Z_to_bv 64 (addr! (AddrA.f_inflateReset + 0x328))) fc None m11 (seg_rom psegs)).
Proof.
    intros MSETF RNG F fc sp lo pv S Q m jk tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits
       lc dc nx sane back rqw rqb wsz whv wnx W x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y11
       y12 y13 y14 y15 y17 y19 y20 y21 y26 y28 y29 y30 y31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST SI SPV LI
       RIMG RSTK RPV SVP RPVS RS SVS RSS m0 m1 m2 m3 m4 m5 mC MI RT SSTK WSR AW ZA ZF TI0 TO0 MS0 OP0 AD0 MR RQWR RQBR
       WBR WR K GOT SHV NSTK ESTK SKB1 SKB2 N512 SHPK SHSK ESSTK LO0 SPR PVR SR SPS SSS SVPB SVSB HN14 HN897 HN512
       ESVP ESVS u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m11 MI11 FR11 SB1' SB2' SB3' SB4' SB5' SB6' SB7' RQW' RQB'
       WIN' TI' TL' SZP' SZS' SZ0' ST' HD MU11 WM11 ADW ra rb.
  (*                speed (                    ): `all: ir_tail ..` one step per sentence *)
  1: A_u16.shz_rd SZS' 1.
  1: zstep.
  1: rewrite ?(sxb_small 0) by lia.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: unfold id in SM.
  1: unfold id in SST.
  1: unfold id in SPV.
  (* the tail's stores write only the state groups (SB1' .. SB7'): the frame and the other cell facts hidden, a munch /
     wmono pair over exactly those writes, the hidden facts carried across after the last store *)
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
         pose proof (munch_refl [(S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 96, S + 108); (S + 120, S + 136);
                                 (S + 160, S + 168); (S + 7160, S + 7168)] mc) as MUT; pose proof (wmono_refl psegs mc) as WMT end.
  all: hide FR11; hide RQW'; hide RQB'; hide WIN'; hide TI'; hide TL'; hide HD; hide ADW.
  (*                the two shadow facts the tail never reads, hidden across its stores too (carried by retr8 below) *)
  all: hide SZP'; hide SZ0'.
  1: zstep.
  1: zstep.
  1: zstep.
  1: (replace (Z.shiftr (S + 12) 3 + 2147450880) with (SVS + 1) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: A_u16.shz_rd SZS' 1.
  1: zstep.
  1: rewrite ?(sxb_small 0) by lia.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: (replace (Z.shiftr (S + 24) 3 + 2147450880) with (SVS + 3) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: A_u16.shz_rd SZS' 3.
  1: zstep.
  1: rewrite ?(sxb_small 0) by lia.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: (replace (Z.shiftr (S + 28) 3 + 2147450880) with (SVS + 3) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: A_u16.shz_rd SZS' 3.
  1: zstep.
  1: rewrite ?(sxb_small 0) by lia.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: (replace (Z.shiftr (S + 32) 3 + 2147450880) with (SVS + 4) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: A_u16.shz_rd SZS' 4.
  1: zstep.
  1: rewrite ?(sxb_small 0) by lia.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: (replace (Z.shiftr (S + 56) 3 + 2147450880) with (SVS + 7) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: A_u16.shz_rd SZS' 7.
  1: zstep.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: (replace (Z.shiftr (S + 96) 3 + 2147450880) with (SVS + 12) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: A_u16.shz_rd SZS' 12.
  1: zstep.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: (replace (Z.shiftr (S + 104) 3 + 2147450880) with (SVS + 13) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: A_u16.shz_rd SZS' 13.
  1: zstep.
  1: rewrite ?(sxb_small 0) by lia.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: (replace (Z.shiftr (S + 160) 3 + 2147450880) with (SVS + 20) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: A_u16.shz_rd SZS' 20.
  1: zstep.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: (replace (Z.shiftr (S + 128) 3 + 2147450880) with (SVS + 16) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: A_u16.shz_rd SZS' 16.
  1: zstep.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: (replace (Z.shiftr (S + 120) 3 + 2147450880) with (SVS + 15) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: A_u16.shz_rd SZS' 15.
  1: zstep.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: (replace (Z.shiftr (S + 7160) 3 + 2147450880) with (SVS + 895) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: A_u16.shz_rd SZS' 895.
  1: zstep.
  1: rewrite ?(sxb_small 0) by lia.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: (replace (Z.shiftr (S + 7164) 3 + 2147450880) with (SVS + 895) by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; symmetry; apply (shb_off S); [lia | lia | exact E' | lia | lia])).
  1: A_u16.shz_rd SZS' 895.
  1: zstep.
  1: rewrite ?(sxb_small 0) by lia.
  1: zstep.
  1: if_false.
  1: zstep.
  1: zstep.
  1: zstep.
  1: retr1 FR11 MUT WMT.
  1: retr1 RQW' MUT WMT.
  1: retr1 RQB' MUT WMT.
  1: retr1 WIN' MUT WMT.
  1: retr1 TI' MUT WMT.
  1: retr1 TL' MUT WMT.
  1: retr1 HD MUT WMT.
  1: retr1 ADW MUT WMT.
  1: retr8 SZP' MUT WMT.
  1: retr8 SZ0' MUT WMT.
  all: clear MUT WMT.
  1: let T := type of SM in change (id T) in SM. 1: let T := type of SST in change (id T) in SST.
  1: let T := type of SPV in change (id T) in SPV.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: zstep.
  1: release_frame FR11 ST' sp.
  1: zstep.
  1: apply evtF_done.
  all: replace (sp - 144 + 144) with sp by lia.
  (*                speed, proof only: the five post facts one per sentence *)
  all: lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
    assert (SZ0f : stk_shz0 psegs mf (sp - 144) 4096)
      by (unfold stk_shz0, shz0; rewrite N512; rewrite <- ESSTK; exact SZ0') end.
  all: lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
    assert (SZPf : shz0 psegs mf pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP') end.
  all: lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
    assert (SZSf : shz0 psegs mf S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS') end.
  all: lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
    assert (RTf : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mf)
      by (apply (rt_cellsA_eq_on m mf RT); intros xx Hxx; apply MU11; cbn [outside];
          unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SKB1 S0 SI; lia) end.
  all: lazymatch goal with |- _ (MS _ _ _ _ _ ?mf _) =>
    assert (TOZSf : rw_cells psegs mf (pv + 40) [CB 16 (repeat (Z_to_bv 8 0) 16); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah);
                                                 C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq); C4 (Z_to_bv 64 0)])
      by (apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs mf (pv + 40)
                          [CB 16 (repeat (Z_to_bv 8 0) 16)] _));
          split; [exact HD|]; cbn [cells_size csize Nat.add]; replace (pv + 40 + Z.of_nat 16) with (pv + 56) by lia; exact TL')
  end.
  (*            K unfolded once, as the intros-time unfolds / the SSTK rewrite had left it *)
  all: unfold airA_tailK, airA_cells1, airk_state1, airk_state0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in K;
       rewrite <- ESSTK in K; rewrite ESTK in K.
  all: eapply K; [exact MU11 | exact WM11 | exact MI11 | exact RTf | exact ST' | exact SZ0f | ].
  all: refine (conj TI' (conj TOZSf (conj ADW (conj SZPf (conj _ (conj RQW' (conj RQB' (conj WIN' SZSf)))))))).
  all: refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))); assumption.
Qed.

(**               (Qed split, proof only): airA_tail_ok from the return of its __asan_memset call to the end (the Qed was 2.0 s u after the join cut); statement = the        proof state there (src/seg/PrbIrf5.v,                ), the proof the original tactics *)
Lemma airA_tailM :
    forall (MSETF : CalleeF6a.asan_memset_run6aF),
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv S : Z),
    forall (Q : machine_state → Prop),
    forall (m : mem),
    forall (jk : list byte),
    forall (tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back rqw rqb wsz whv wnx W : Z),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y17 y19 y20 y21 y26 y28 y29 y30 y31 : word),
    forall (LO : lo + 144 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp - 144 - 4096),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVM : 0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47),
    forall (PVA : pv + 112 <= lo ∨ sp <= pv),
    forall (PI : AddrA.img_hi <= pv),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S ∧ S + 7176 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 7176 <= 2 ^ 47),
    forall (SST : S + 7176 <= lo ∨ sp <= S),
    forall (SI : AddrA.img_hi <= S),
    forall (SPV : pv + 112 <= S ∨ S + 7176 <= pv),
    forall (LI : AddrA.img_hi <= lo),
    forall (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (RSTK : rng RNG (sp - 144 - 4096) (144 + 4096)),
    forall (RPV : rng RNG pv 112),
    forall (SVP : Z),
    forall (RPVS : rng RNG SVP 14),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (m0 m1 m2 m3 m4 m5 m6 : mem),
    forall (ST : stk psegs m6 lo (sp - 144)),
    forall (MI : mem_inv psegs m6),
    forall (RT : rt_cellsA m),
    forall (SSTK : Z),
    forall (WSR : CalleeF6a.win_shad_rng RNG (pv + 40) 16),
    forall (SZP : u8ro psegs m6 SVP (repeat (Z_to_bv 8 0) 14)),
    forall (AW : Callee6a.asan_win m (pv + 40) 16),
    forall (RQW : rw_cells psegs m6 (S + 20) [C4 (Z_to_bv 64 rqw)]),
    forall (SZS : u8ro psegs m6 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (ZA : 0 < zah < 2 ^ 64),
    forall (ZF : 0 < zfh < 2 ^ 64),
    forall (TI0 : 0 <= tin < 2 ^ 64),
    forall (TO0 : 0 <= tout < 2 ^ 64),
    forall (MS0 : 0 <= msg < 2 ^ 64),
    forall (OP0 : 0 <= opq < 2 ^ 64),
    forall (AD0 : 0 <= adl < 2 ^ 64),
    forall (MR : 16180 <= mode <= 16211),
    forall (RQWR : 0 <= rqw < 2 ^ 31),
    forall (RQBR WBR : 0 <= rqb < 2 ^ 31),
    forall (WR : 0 <= W < 2 ^ 64),
    forall (K : airA_tailK Q F fc sp lo pv S m zah zfh opq adl rqw rqb W x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y3 y4),
    forall (GOT : rw_cells psegs m6 ShadowA.A_SHGOT [C8 (Z_to_bv 64 AddrA.d___asan_shadow_memory_dynamic_address)]),
    forall (SHV : rw_cells psegs m6 AddrA.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)]),
    forall (NSTK : Z.of_nat (nshz (sp - 144 - 4096) 4096) = 512),
    forall (ESTK : shadow_of (sp - 144) = SSTK + 512),
    forall (SKB1 : 2147450880 <= SSTK),
    forall (SKB2 : SSTK + 512 <= 17594333495296),
    forall (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat),
    forall (SHPK : SVP + 14 <= SSTK ∨ SSTK + 512 <= SVP),
    forall (SHSK : SVS + 897 <= SSTK ∨ SSTK + 512 <= SVS),
    forall (ESSTK : id (SSTK = shadow_of (sp - 144 - 4096))),
    forall (LO0 : 0 <= lo),
    forall (SPR : 0 <= sp <= 2 ^ 47),
    forall (PVR : 0 < pv ∧ pv + 112 <= 2 ^ 47),
    forall (SR : 0 < S ∧ S + 7176 <= 2 ^ 47),
    forall (SPS : 0 <= SVP ∧ SVP + 14 <= sp - 4240),
    forall (SSS : 0 <= SVS ∧ SVS + 897 <= sp - 4240),
    forall (SVPB : 2147450880 <= SVP ∧ SVP + 14 <= 17594333495296),
    forall (SVSB : 2147450880 <= SVS ∧ SVS + 897 <= 17594333495296),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512),
    forall (ESVP : id (SVP = pv ≫ 3 + 2147450880)),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (MU : munch [(sp - 144 - 4096, sp); (SSTK, SSTK + 512); ( pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168)] m m6),
    forall (WM : wmono psegs m m6),
    forall (SB1 : rw_cells psegs m6 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 last); C4 (Z_to_bv 64 rqw)]),
    forall (RQB : rw_cells psegs m6 (S + 64) [C4 (Z_to_bv 64 rqb); C4 (Z_to_bv 64 rqb); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]),
    forall (SB3 : rw_cells psegs m6 (S + 48) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 head)]),
    forall (TI : rw_cells psegs m6 (pv + 16) [C8 (Z_to_bv 64 0)]),
    forall (TOZS : rw_cells psegs m6 (pv + 40) [C8 (Z_to_bv 64 tout); C8 (Z_to_bv 64 msg); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq); C4 (Z_to_bv 64 0)]),
    forall (FR : rw_cells psegs m6 (sp - 144) [CB 40 jk; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (AD : rw_cells psegs m6 (pv + 96) [C8 (Z_to_bv 64 adl)]),
    forall (SB2 : rw_cells psegs m6 (S + 24) [C4 (Z_to_bv 64 hd); C4 (Z_to_bv 64 fl); C4 (Z_to_bv 64 dm)]),
    forall (SB4 : rw_cells psegs m6 (S + 96) [C8 (Z_to_bv 64 hold); C4 (Z_to_bv 64 bits)]),
    forall (SB5 : rw_cells psegs m6 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (SB6 : rw_cells psegs m6 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SB7 : rw_cells psegs m6 (S + 7160) [C4 (Z_to_bv 64 sane); C4 (Z_to_bv 64 back)]),
    forall (WIN : rw_cells psegs m6 (S + 88) [C8 (Z_to_bv 64 W)]),
    forall (SZ0 : u8ro psegs m6 SSTK (repeat (Z_to_bv 8 0) 512)),
    forall (MAPD : MemRel.mapped m6 (pv + 40) 16),
    forall (SZPf : shz0 psegs m6 pv 112),
    forall (SHZD : shz psegs m6 (pv + 40) 16),
    forall (AWD : Callee6a.asan_win m6 (pv + 40) 16),
    forall (RTc : rt_cellsA m6),
    forall (SZ0c : stk_shz0 psegs m6 (sp - 144) 4096),
    forall (MAPS : MemRel.mapped m6 (sp - 144 - 4096) 4096),
    forall (ms' : machine_state),
    forall (POST : CalleeF6a.asan_memsetF_post (Z_to_bv 64 (addr! (AddrA.f_inflateReset + 0x2f4))) (Z_to_bv 64 (sp - 144)) y3 y4 (Z_to_bv 64 S) (Z_to_bv 64 (S + 8)) (Z_to_bv 64 (S + 16)) (Z_to_bv 64 (SVS + 1)) (Z_to_bv 64 pv) y21 (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 8)) (Z_to_bv 64 (SVP + 9)) (Z_to_bv 64 (SVP + 7)) y26 (Z_to_bv 64 S) F fc m6 (pv + 40) 0 16 ms'),
    evtF psegs RNG Q ms'.
Proof.
    intros MSETF RNG F fc sp lo pv S Q m jk tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits
       lc dc nx sane back rqw rqb wsz whv wnx W x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y11
       y12 y13 y14 y15 y17 y19 y20 y21 y26 y28 y29 y30 y31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST SI SPV LI
       RIMG RSTK RPV SVP RPVS RS SVS RSS m0 m1 m2 m3 m4 m5 m6 ST MI RT SSTK WSR SZP AW RQW SZS ZA ZF TI0 TO0 MS0 OP0
       AD0 MR RQWR RQBR WBR WR K GOT SHV NSTK ESTK SKB1 SKB2 N512 SHPK SHSK ESSTK LO0 SPR PVR SR SPS SSS SVPB SVSB
       HN14 HN897 HN512 ESVP ESVS MU WM SB1 RQB SB3 TI TOZS FR AD SB2 SB4 SB5 SB6 SB7 WIN SZ0 MAPD SZPf SHZD AWD RTc
       SZ0c MAPS ms' POST.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m11 & EMS & FL & AG & SZ11 & GR & MI11).
  subst ms'.
  change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SZ11, MI11.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
    replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
  rewrite unsigned_lit in AG, SZ11 by lia.
  lazymatch type of AG with OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.agree_out _ ?mc _ => rename mc into mC end.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in AG, SZ11.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.StackA.stk_out in AG.
  rewrite N512 in AG.
  unfold id in ESSTK. rewrite <- ESSTK in AG. change (Z.of_nat 512) with 512 in AG.
  (* split total_out and msg (the 16 bytes memset wrote) off the tail state / zalloc / zfree / opaque / data_type *)
  pose proof TOZS as TOZS0.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs mC (pv + 40)
                  [C8 (Z_to_bv 64 tout); C8 (Z_to_bv 64 msg)] _)) in TOZS.
  destruct TOZS as [_ TL0]. cbn [cells_size csize Nat.add] in TL0. replace (pv + 40 + Z.of_nat 16) with (pv + 56) in TL0 by lia.
  (* what memset left alone: the frame, the state, the strm's other fields, the two shadow blocks *)
  assert (FR11 : rw_cells psegs m11 (sp - 144) _)
    by (eapply rw_cells_agree; [exact FR| exact AG|]; intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx;
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH; clear - Hxx HH PVA LO SKB2 SPL; lia).
  assert (SB1' : rw_cells psegs m11 S _) by (eapply rw_cells_agree; [exact SB1| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH SPV SST SM SKB1 SKB2 LO; lia).
  assert (SB2' : rw_cells psegs m11 (S + 24) _) by (eapply rw_cells_agree; [exact SB2| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH SPV SST SM SKB1 SKB2 LO; lia).
  assert (SB3' : rw_cells psegs m11 (S + 48) _) by (eapply rw_cells_agree; [exact SB3| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH SPV SST SM SKB1 SKB2 LO; lia).
  assert (SB4' : rw_cells psegs m11 (S + 96) _) by (eapply rw_cells_agree; [exact SB4| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH SPV SST SM SKB1 SKB2 LO; lia).
  assert (SB5' : rw_cells psegs m11 (S + 120) _) by (eapply rw_cells_agree; [exact SB5| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH SPV SST SM SKB1 SKB2 LO; lia).
  assert (SB6' : rw_cells psegs m11 (S + 160) _) by (eapply rw_cells_agree; [exact SB6| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH SPV SST SM SKB1 SKB2 LO; lia).
  assert (SB7' : rw_cells psegs m11 (S + 7160) _) by (eapply rw_cells_agree; [exact SB7| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH SPV SST SM SKB1 SKB2 LO; lia).
  assert (RQW' : rw_cells psegs m11 (S + 20) _) by (eapply rw_cells_agree; [exact RQW| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH SPV SST SM SKB1 SKB2 LO; lia).
  assert (RQB' : rw_cells psegs m11 (S + 64) _) by (eapply rw_cells_agree; [exact RQB| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH SPV SST SM SKB1 SKB2 LO; lia).
  assert (WIN' : rw_cells psegs m11 (S + 88) _) by (eapply rw_cells_agree; [exact WIN| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH SPV SST SM SKB1 SKB2 LO; lia).
  assert (TI' : rw_cells psegs m11 (pv + 16) _) by (eapply rw_cells_agree; [exact TI| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH PVA PVM SKB1 SKB2 LO; lia).
  assert (AD' : rw_cells psegs m11 (pv + 96) _) by (eapply rw_cells_agree; [exact AD| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH PVA PVM SKB1 SKB2 LO; lia).
  assert (TL' : rw_cells psegs m11 (pv + 56) _) by (eapply rw_cells_agree; [exact TL0| exact AG|];
    intros xx Hxx HH; cbn [cells_size csize Nat.add] in Hxx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hxx HH PVA PVM SKB1 SKB2 LO; lia).
  assert (SZP' : u8ro psegs m11 SVP (repeat (Z_to_bv 8 0) 14)) by (unfold u8ro in *; eapply bytes_at_agree; [exact SZP| exact AG|];
    intros i Hi HH; rewrite repeat_length in Hi; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hi HH SVPB SHPK PVM SPL; lia).
  assert (SZS' : u8ro psegs m11 SVS (repeat (Z_to_bv 8 0) 897)) by (unfold u8ro in *; eapply bytes_at_agree; [exact SZS| exact AG|];
    intros i Hi HH; rewrite repeat_length in Hi; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in HH;
    clear - Hi HH SVSB SHSK PVM SPL; lia).
  assert (SZ0' : u8ro psegs m11 SSTK (repeat (Z_to_bv 8 0) 512))
    by (unfold stk_shz0, shz0 in SZ11; rewrite N512 in SZ11; rewrite <- ESSTK in SZ11; exact SZ11).
  assert (ST' : stk psegs m11 lo (sp - 144)).
  { destruct ST as (S0' & S1' & S2'). split; [exact S0'|]. split; [exact S1'|]. intros a Ha.
    destruct (S2' a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
    assert (NN : m11 (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
    split.
    - unfold wview. destruct (m11 (wa a)) eqn:E; [discriminate| contradiction].
    - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
      destruct (m11 (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
  assert (RT11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m11)
    by (apply (rt_cellsA_eq_on mC m11 RTc); intros xx Hxx; apply AG;
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges]; clear - Hxx PI LI LO SKB1; lia).
  (* the two cells memset wrote: zero *)
  assert (WR16 : wr_at psegs mC (pv + 40) 16)
    by (destruct TOZS0 as [_ WRT]; cbn [cells_size csize Nat.add] in WRT; destruct WRT as (W0 & W1 & W2);
        split; [lia|]; split; [lia|]; intros i Hi; apply W2; lia).
  pose proof (wr_at_transport psegs mC m11 (pv + 40) 16 WR16 (wmono_grow psegs mC m11 GR)) as WR16'.
  pose proof (A_zallocA.filled_cells m11 (pv + 40) 16 FL WR16' ltac:(lia) ltac:(lia) ltac:(lia)) as HD16.
  assert (HD : rw_cells psegs m11 (pv + 40) [CB 16 (repeat (Z_to_bv 8 0) 16)]) by exact HD16.
  (* the frame facts across memset *)
  pose proof (A_zallocA.agree_out_munch _ _ _ AG) as MUm. cbn [A_zallocA.fr_ivs] in MUm.
  assert (MU11 : munch [(sp - 144 - 4096, sp); (SSTK, SSTK + 512); (pv + 16, pv + 24); (pv + 40, pv + 56);
                        (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
                        (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136);
                        (S + 160, S + 168); (S + 7160, S + 7168)] m m11).
  { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MUm].
    unfold sub_fp. intros xx Hxx. cbn [outside] in *. destruct Hxx as (H1 & H2 & H3 & H4 & _).
    repeat split; try exact I; clear - H1 H2 H4; lia. }
  pose proof (wmono_trans psegs _ _ _ WM (wmono_grow psegs mC m11 GR)) as WM11.
  clear FR SB1 SB2 SB3 SB4 SB5 SB6 SB7 RQW RQB WIN TI AD TL0 SZP SZS SZ0 ST RTc MAPD SZPf SHZD AWD SZ0c MAPS WR16 WR16' HD16
    FL AG TOZS0 MU MUm WM GR SZ11.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV. hide SHPK. hide SHSK.
  (* srl a0,s2,3 ; add ; lb shadow(S + 16) ; bnez ; lwu a1 = wrap (now the requested wrap) ; beqz *)
  zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS' 2. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
  zstep. zstep. rewrite (zx32_lit rqw) by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KW; zify_cond KW end.
  (* wrap <> 0: add a0,s4,96 ; srl ; add ; lbu shadow(pv + 96) ; bnez ; and a1,a1,1 ; sd -> adler *)
  (*                one step per sentence (one sentence: 2.8 s u) *)
  2: zstep. 2: zstep. 2: zstep. 2: sh_atx ESVP SVP pv (pv + 96) 12. 2: sh_rd SZP' 12. 2: zstep. 2: zstep. 2: if_false.
  2: zstep. 2: (unhide PVM; unhide PVA; unhide SPV).
  (*                the adler store with the three shadow facts hidden (2.2 s u with them visible), carried after *)
  2: (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        pose proof (munch_refl [(pv + 96, pv + 104)] mc) as MUA; pose proof (wmono_refl psegs mc) as WMA end;
      hide SZP'; hide SZS'; hide SZ0').
  2: zstep.
  2: (retr8 SZP' MUA WMA; retr8 SZS' MUA WMA; retr8 SZ0' MUA WMA; clear MUA WMA).
  2: (hide PVM; hide PVA; hide SPV).
  (* both paths at [a1115]: adler as the statement has it *)
  all: lazymatch type of AD' with rw_cells _ ?mm _ _ =>
         assert (ADW : rw_cells psegs mm (pv + 96) [C8 (Z_to_bv 64 (if rqw =? 0 then adl else Z.land rqw 1))])
           by (first [ replace (rqw =? 0) with true by (symmetry; apply Z.eqb_eq; exact KW)
                     | replace (rqw =? 0) with false by (symmetry; apply Z.eqb_neq; exact KW) ]; exact AD')
       end; clear AD' KW.
  1: exact (airA_joinT MSETF RNG F fc sp lo pv S Q m jk tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot
     head hold bits lc dc nx sane back rqw rqb wsz whv wnx W x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4
     y5 y6 y7 y11 y12 y13 y14 y15 y17 y19 y20 y21 y26 y28 y29 y30 y31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST
     SI SPV LI RIMG RSTK RPV SVP RPVS RS SVS RSS m0 m1 m2 m3 m4 m5 mC MI RT SSTK WSR AW ZA ZF TI0 TO0 MS0 OP0 AD0 MR
     RQWR RQBR WBR WR K GOT SHV NSTK ESTK SKB1 SKB2 N512 SHPK SHSK ESSTK LO0 SPR PVR SR SPS SSS SVPB SVSB HN14 HN897
     HN512 ESVP ESVS u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m11 MI11 FR11 SB1' SB2' SB3' SB4' SB5' SB6' SB7' RQW'
     RQB' WIN' TI' TL' SZP' SZS' SZ0' ST' HD MU11 WM11 ADW (Z_to_bv 64 rqw) (Z_to_bv 64 0)).
  (* the wrap <> 0 path, now the only goal *)
  1: exact (airA_joinT MSETF RNG F fc sp lo pv S Q m jk tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot
     head hold bits lc dc nx sane back rqw rqb wsz whv wnx W x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4
     y5 y6 y7 y11 y12 y13 y14 y15 y17 y19 y20 y21 y26 y28 y29 y30 y31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST
     SI SPV LI RIMG RSTK RPV SVP RPVS RS SVS RSS m0 m1 m2 m3 m4 m5 mC MI RT SSTK WSR AW ZA ZF TI0 TO0 MS0 OP0 AD0 MR
     RQWR RQBR WBR WR K GOT SHV NSTK ESTK SKB1 SKB2 N512 SHPK SHSK ESSTK LO0 SPR PVR SR SPS SSS SVPB SVSB HN14 HN897
     HN512 ESVP ESVS u0 u1 u2 b1 (Z_to_bv 64 0) b3 b4 b5 b6 b7 u3 u4 u5 u6 m6 MI11 FR11 SB1' SB2' SB3' SB4' SB5' SB6'
     SB7' RQW' RQB' WIN' TI' TL' SZP' SZS' SZ0' ST' HD MU11 WM11 ADW (Z_to_bv 64 (Z.land rqw 1)) (Z_to_bv 64 (pv + 96))).
Qed.

Lemma airA_tail_ok : airA_tail.
Proof.
  unfold airA_tail.
  intros MSETF RNG F fc sp lo pv S Q m jk tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc
    nx sane back rqw rqb wsz whv wnx W
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y17 y19 y20 y21 y26 y28 y29 y30 y31
    GEO FP ST MI RT SZ0 WSR FR CELLS VALS K.
  (*                K folded into one constant for the whole walk (unfolded before its use at the end) *)
  change (airA_tailK Q F fc sp lo pv S m zah zfh opq adl rqw rqb W x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y3 y4)
    in K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct CELLS as (TI & TOZS & AD & SZP & AW & S0C & RQW & RQB & WIN & SZS).
  destruct S0C as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
  destruct VALS as (ZA & ZF & TI0 & TO0 & MS0 & OP0 & AD0 & MR & RQWR & RQBR & WBR & WR).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IR, A_IR_RA_MS, A_IR_K, airA_cells1, airk_state1, airk_state0 in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  (* the memset stack window's shadow, as an atom SSTK with its 512 bytes *)
  destruct (shStkF 144 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  assert (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat) by lia.
  unfold stk_shz0, shz0 in SZ0. rewrite N512 in SZ0.
  pose proof (sh_apart_stkF 144 pv 112 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - PVA LO; lia)) as SHPK.
  pose proof (sh_apart_stkF 144 S 7176 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - SST LO; lia)) as SHSK.
  rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SHPK.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SHSK.
  change (Z.of_nat (Z.to_nat (112 / 8))) with 14 in SHPK. change (Z.of_nat (Z.to_nat (7176 / 8))) with 897 in SHSK.
  set (SSTK := shadow_of (sp - 144 - 4096)) in *.
  assert (ESSTK : id (SSTK = shadow_of (sp - 144 - 4096))) by reflexivity. clearbody SSTK.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, SHPK, SHSK |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHPK, SHSK, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  (* the three shadow registers, as offsets of the z_stream's shadow atom *)
  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVP SVP pv (pv + 56) 7.
  pose proof (munch_refl [(sp - 144 - 4096, sp); (SSTK, SSTK + 512); (pv + 16, pv + 24); (pv + 40, pv + 56);
                          (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
                          (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136);
                          (S + 160, S + 168); (S + 7160, S + 7168)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  hide SHPK. hide SHSK.
  (*                speed, proof only: the stores up to the memset call write only wrap, the window counters, total,
     total_in and data_type: the other cell facts hidden across them and carried across once before the call *)
  pose proof (munch_refl [(S + 16, S + 20); (S + 72, S + 84); (S + 48, S + 56); (pv + 16, pv + 24); (pv + 88, pv + 92)] m)
    as MUP.
  pose proof (wmono_refl psegs m) as WMP.
  hide FR. hide AD. hide SB2. hide SB4. hide SB5. hide SB6. hide SB7. hide WIN.
  hide SZ0.   (*                the stack shadow, not read before memset: carried by retr8 with the cells *)
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  (* [a1115]: add a1,s11,20 ; srl ; add ; lb shadow(S + 20) ; bnez ; add a1,s11,16 ; srl ; add ; lb a4 = shadow(S + 16) ;
     lw a3 = reqwrap ; bnez a4 ; sw a3 -> wrap *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 20) 2. sh_rd SZS 2. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. rewrite (sx32_small rqw) by lia. zstep. if_false.
  unhide SM. unhide SST. unhide SPV. zstep. hide SM. hide SST. hide SPV.
  (* wsize, whave, wnext := 0: add ; srl ; add ; lb shadow ; bnez ; sw zero, three times *)
  unhide SM. unhide SST. unhide SPV.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 72) 9. sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep.
  hide SM. hide SST. hide SPV.
  (* inflateResetKeep's inflateStateCheck: lbu shadow(pv + 64) via s7 ; bnez ; ld zalloc ; beqz ; lbu shadow(pv + 72)
     via s8 ; bnez ; ld zfree ; beqz ; lbu shadow(pv + 56) via s9 ; bnez ; ld s0 = state ; beqz *)
  sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. brF_f K6. clear K6.
  sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep. brF_f K7. clear K7.
  sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. brF_f K8. clear K8.
  (* srl a1,s0,3 ; add ; lbu shadow(S) ; bnez ; ld state->strm ; bne a1,a0 *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K9. clear K9.
  (* add s1,s0,8 ; srl s3 ; add s3 ; lb shadow(S + 8) ; bnez ; lw mode ; addw a1,a1,a6 ; li 31 ; bltu *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false.
  zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K10. clear K10.
  (* add a1,s0,48 ; srl ; add ; lbu shadow(S + 48) ; bnez ; sd zero -> total *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS 6. zstep. zstep. if_false.
  unhide SM. unhide SST. unhide SPV. zstep. hide SM. hide SST. hide SPV.
  (* add a1,a0,16 ; srl ; add ; lbu shadow(pv + 16) ; bnez ; sd zero -> total_in *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 16) 2. sh_rd SZP 2. zstep. zstep. if_false.
  unhide PVM. unhide PVA. unhide SPV. zstep. hide PVM. hide PVA. hide SPV.
  (* add a1,a0,88 ; srl ; add ; lb shadow(pv + 88) ; bnez ; mv s4,a0 ; add a0,a0,40 ; sw zero -> data_type *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 88) 11. sh_rd SZP 11. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false. zstep. zstep.
  unhide PVM. unhide PVA. unhide SPV. zstep. hide PVM. hide PVA. hide SPV.
  unhide PVM. unhide SM. unhide PVA. unhide SST. unhide SPV.
  retr1 FR MUP WMP. retr1 AD MUP WMP. retr1 SB2 MUP WMP. retr1 SB4 MUP WMP. retr1 SB5 MUP WMP.
  retr1 SB6 MUP WMP. retr1 SB7 MUP WMP. retr1 WIN MUP WMP. retr8 SZ0 MUP WMP. clear MUP WMP.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  (* add s2,s0,16 ; li a2,16 ; li a1,0 ; jal __asan_memset *)
  zstep. zstep. zstep. zstep.
  (* __asan_memset(pv + 40, 0, 16): mmap-port's footprint contract, at the current memory mc *)
  unhide PVM. unhide SM. unhide PVA. unhide SST. unhide SPV. unhide SHPK. unhide SHSK.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    assert (MAPD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped mc (pv + 40) 16)
      by (pose proof (A_zallocA.cells_mapped mc (pv + 40) _ TOZS ltac:(lia)) as MP; cbn [cells_size csize Nat.add] in MP;
          intros xx Hxx; apply MP; lia);
    assert (SZPf : shz0 psegs mc pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SHZD : shz psegs mc (pv + 40) 16)
      by (apply shz0_shz; [lia | lia | apply (shz0_sub psegs mc pv 112); [lia | lia | lia | lia | lia | exact SZPf]]);
    pose proof (A_uwbodyF.asan_win_wmono m mc (pv + 40) 16 AW WM) as AWD;
    assert (RTc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mc)
      by (apply (rt_cellsA_eq_on m mc RT); intros xx Hxx; apply MU; cbn [outside]; repeat split; try exact I; lia);
    assert (SZ0c : stk_shz0 psegs mc (sp - 144) 4096)
      by (unfold stk_shz0, shz0; rewrite N512; unfold id in ESSTK; rewrite <- ESSTK; exact SZ0);
    pose proof (A_uwbodyF.stk_mappedA mc lo (sp - 144) (sp - 144 - 4096) 4096 ST LI ltac:(lia) ltac:(lia)) as MAPS
  end.
  eapply evtF_cut.
  { eapply (MSETF RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (pv + 40) 0 16);
      rewrite ?unsigned_lit by lia;
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs;
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
    all: first [ assumption | reflexivity | (intros _; split; assumption) | (intros _; assumption)
               | (unfold HIGHMEM_LO; lia) | (eapply rng_sub; [exact RSTK| lia| lia]) | (eapply rng_sub; [exact RPV| lia| lia])
               | lia ]. }
  intros ms' POST.
  exact (airA_tailM MSETF RNG F fc sp lo pv S Q m jk tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head
     hold bits lc dc nx sane back rqw rqb wsz whv wnx W x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5
     y6 y7 y11 y12 y13 y14 y15 y17 y19 y20 y21 y26 y28 y29 y30 y31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST SI
     SPV LI RIMG RSTK RPV SVP RPVS RS SVS RSS m0 m1 m2 m3 m4 m5 m6 ST MI RT SSTK WSR SZP AW RQW SZS ZA ZF TI0 TO0 MS0
     OP0 AD0 MR RQWR RQBR WBR WR K GOT SHV NSTK ESTK SKB1 SKB2 N512 SHPK SHSK ESSTK LO0 SPR PVR SR SPS SSS SVPB SVSB
     HN14 HN897 HN512 ESVP ESVS MU WM SB1 RQB SB3 TI TOZS FR AD SB2 SB4 SB5 SB6 SB7 WIN SZ0 MAPD SZPf SHZD AWD RTc
     SZ0c MAPS ms' POST).
Qed.

(*               speed, proof only: airA_fr's continuation premise as one constant (as airA_tailK) *)
Definition airA_frK (RNG : footprint) (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (m : mem)
    (tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back rqw rqb wb wsz whv wnx W : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) : Prop :=
  forall (m' : mem) (jk : list byte),
    munch [(sp - 144, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
    stk psegs m' lo (sp - 144) ->
    airA_frame sp m' jk pv S x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    airA_cells m' pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb wb wsz whv wnx W ->
    evtF psegs RNG Q
      (MS (mkR (Z_to_bv 64 A_IR_RA_ZF) (Z_to_bv 64 (sp - 144)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 zfh) x14 (Z_to_bv 64 (S + 68))
               (Z_to_bv 64 A_IR_K) x17
               (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (shadow_of (S + 64))) (Z_to_bv 64 (S + 64)) (Z_to_bv 64 (S + 88))
               (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (shadow_of (pv + 72)))
               (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (S + 64))) (Z_to_bv 64 S) x28 x29 x30 x31)
          F (Z_to_bv 64 zfh) fc None m' (seg_rom psegs)).

(** [airA_fr]: the head to the zfree hook's entry *)
Lemma airA_fr_ok : airA_fr.
Proof.
  unfold airA_fr.
  intros RNG F fc sp lo pv S Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
    rqw rqb wb wsz whv wnx W
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT CELLS VALS ZF2 NEQ WNZ K.
  (*                K folded for the walk, unfolded before its use at the end *)
  change (airA_frK RNG Q F fc sp lo pv S m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc
            nx sane back rqw rqb wb wsz whv wnx W x1 x3 x4 x5 x6 x7 x8 x9 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
            x28 x29 x30 x31) in K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct CELLS as (TI & TOZS & AD & SZP & AW & S0C & RQW & RQB & WIN & SZS).
  destruct S0C as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
  destruct VALS as (ZA & ZF & TI0 & TO0 & MS0 & OP0 & AD0 & MR & RQWR & RQBR & WBR & WR).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IR, A_IR_RA_ZF, A_IR_K, airA_frame, airA_cells, airk_state0 in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 144, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* PROLOGUE: the frame, the 13 saves (apart from the strm and the state), li a2,-2 ; beqz a0 *)
  zstep. carve_frame 144%nat ST.
  hide TI. hide TOZS. hide AD. hide RQW. hide RQB. hide WIN. hide SB1. hide SB2. hide SB3. hide SB4. hide SB5. hide SB6. hide SB7.
  hide SZP. hide SZS.   (*                the two shadow facts too (retr8) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  retr1 TI MU WM. retr1 TOZS MU WM. retr1 AD MU WM. retr1 RQW MU WM. retr1 RQB MU WM. retr1 WIN MU WM.
  retr1 SB1 MU WM. retr1 SB2 MU WM. retr1 SB3 MU WM. retr1 SB4 MU WM. retr1 SB5 MU WM. retr1 SB6 MU WM. retr1 SB7 MU WM.
  retr8 SZP MU WM. retr8 SZS MU WM.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  zstep. zstep. brF_f K0. clear K0.
  (* inflateStateCheck. auipc ; ld GOT ; ld s6 = SHB ; add s0,a0,64 ; srl s7 ; add s7 ; lbu shadow(pv + 64) ; bnez ;
     ld zalloc ; beqz *)
  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* add s1,a0,72 ; srl s8 ; add ; lbu shadow(pv + 72) ; bnez ; ld zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* add s2,a0,56 ; srl s9 ; add ; lbu shadow(pv + 56) ; bnez ; ld state ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* srl a3,a1,3 ; add ; lbu shadow(S) ; bnez ; ld state->strm ; bne a3,a0 *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  (* add a1,a1,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; lw mode ; lui ; add a6 ; addw ; li 31 ; bltu *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K5. clear K5.
  (* lbu a1,0(s9) (shadow(pv + 56) again) ; bnez ; ld s11 = state *)
  zstep. zstep. if_false. zstep.
  (* add a5,s11,68 ; srl s10 ; add s10 ; lb shadow(S + 68) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false.
  (* add s4,s11,64 ; srl s3 ; add s3 ; lb a3 = shadow(S + 64) ; lw a1 = wbits ; bnez a3 ; lw a3 = reqbits ; beq a1,a3 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 64) 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. rewrite (sx32_small wb) by lia. zstep. if_false. zstep. rewrite (sx32_small rqb) by lia.
  zstep. brF_f KQ. clear KQ.
  (* add s5,s11,88 ; srl a1 ; add a3 ; lbu shadow(S + 88) ; bnez ; ld a1 = window ; beqz a1 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11. zstep. zstep. if_false.
  zstep. zstep. brF_f KW. clear KW.
  (* lbu a2,0(s8) (shadow(pv + 72) again) ; bnez ; sd a3,8(sp) ; sd a5,16(sp) ; sd a6,24(sp) *)
  (*                the re-read's byte fact made first (without it the load searched every fact: 2.4 s u) *)
  sh_rd SZP 9. zstep. zstep. if_false.
  (*                the four spills write only the frame scratch: the 13 cell facts and the two shadow facts hidden
     across them (each spill was 2.7-3.0 s u with every fact visible) and carried once over a frame-only munch / wmono
     pair made HERE (retr1 / retr8 need the pair to start at the hidden facts' memory) *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (munch_refl [(sp - 144, sp)] mc) as MUS; pose proof (wmono_refl psegs mc) as WMS end.
  hide TI. hide TOZS. hide AD. hide RQW. hide RQB. hide WIN. hide SB1. hide SB2. hide SB3. hide SB4. hide SB5. hide SB6. hide SB7.
  hide SZP. hide SZS.
  unhide PVM. unhide SM. unhide PVA. unhide SST. unhide SPV.
  zstep. zstep. zstep.
  retr8 SZP MUS WMS.   (* read next, at pv + 80; visible for the fourth spill *)
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  (* add a2,a0,80 ; srl a3 ; add ; lbu shadow(pv + 80) ; bnez ; sd a0,32(sp) ; ld a3 = zfree ; ld a0 = opaque ; jalr a3 *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false.
  unhide PVM. unhide SM. unhide PVA. unhide SST. unhide SPV.
  zstep.
  retr1 TI MUS WMS. retr1 TOZS MUS WMS. retr1 AD MUS WMS. retr1 RQW MUS WMS. retr1 RQB MUS WMS. retr1 WIN MUS WMS.
  retr1 SB1 MUS WMS. retr1 SB2 MUS WMS. retr1 SB3 MUS WMS. retr1 SB4 MUS WMS. retr1 SB5 MUS WMS. retr1 SB6 MUS WMS.
  retr1 SB7 MUS WMS. retr8 SZS MUS WMS. clear MUS WMS.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  zstep. zstep. zstep.
  rewrite ret_pc_even by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZPf : shz0 psegs mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZSf : shz0 psegs mm S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mm)
      by (apply (rt_cellsA_eq_on m mm RT); intros xx Hxx; apply MU; cbn [outside]; repeat split; try exact I; lia);
    pose proof (A_uwbodyF.asan_win_wmono m mm (pv + 40) 16 AW WM) as AWf
  end.
  sh_back ESVP SVP pv (pv + 64) 8. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVP SVP pv (pv + 56) 7.
  sh_back ESVS SVS S (S + 64) 8. sh_back ESVS SVS S (S + 88) 11.
  (* a6: the register holds the constant as Z_to_bv 64 (-16180); the statement (and the spilled cell) name the word *)
  replace (Z_to_bv 64 (-16180)) with (Z_to_bv 64 18446744073709535436) by (apply bv_eq; vm_compute; reflexivity).
  unfold airA_frK, A_IR, A_IR_RA_ZF, A_IR_K, airA_frame, airA_cells, airk_state0,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in K.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | ].
  refine (conj TI (conj TOZS (conj AD (conj SZPf (conj AWf (conj _ (conj RQW (conj RQB (conj WIN SZSf))))))))).
  refine (conj SB1 (conj SB2 (conj SB3 (conj SB4 (conj SB5 (conj SB6 SB7)))))).
Qed.

(** [airA]: nothing freed: the head, then the tail *)
(**               (Qed split, proof only): airA_ok from the wbits = reqbits test to the end (airA_ok Qed was 2.1 s u); statement = the        proof state there (src/seg/PrbIrf6.v,                ), the proof the original tactics *)
Lemma airA_okB :
    forall (MSETF : CalleeF6a.asan_memset_run6aF),
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv S : Z),
    forall (Q : machine_state → Prop),
    forall (m : mem),
    forall (tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back rqw rqb wb wsz whv wnx W : Z),
    forall (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (LO : lo + 144 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp + -144 - 4096),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVM : id (0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47)),
    forall (PVA : id (pv + 112 <= lo ∨ sp <= pv)),
    forall (PI : AddrA.img_hi <= pv),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : id (0 <= S ∧ S + 7176 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 7176 <= 2 ^ 47)),
    forall (SST : id (S + 7176 <= lo ∨ sp <= S)),
    forall (SI : AddrA.img_hi <= S),
    forall (SPV : id (pv + 112 <= S ∨ S + 7176 <= pv)),
    forall (LI : AddrA.img_hi <= lo),
    forall (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (RSTK : rng RNG (sp + -144 - 4096) (144 + 4096)),
    forall (RPV : rng RNG pv 112),
    forall (SVP : Z),
    forall (RPVS : rng RNG SVP 14),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (m0 : mem),
    forall (MI : mem_inv psegs m0),
    forall (RT : rt_cellsA m),
    forall (SSTK : Z),
    forall (WSR : CalleeF6a.win_shad_rng RNG (pv + 40) 16),
    forall (AW : Callee6a.asan_win m (pv + 40) 16),
    forall (ZA : 0 < zah < 2 ^ 64),
    forall (ZF : 0 < zfh < 2 ^ 64),
    forall (TI0 : 0 <= tin < 2 ^ 64),
    forall (TO0 : 0 <= tout < 2 ^ 64),
    forall (MS0 : 0 <= msg < 2 ^ 64),
    forall (OP0 : 0 <= opq < 2 ^ 64),
    forall (AD0 : 0 <= adl < 2 ^ 64),
    forall (MR : 16180 <= mode <= 16211),
    forall (RQWR : 0 <= rqw < 2 ^ 31),
    forall (RQBR : 0 <= rqb < 2 ^ 31),
    forall (WBR : 0 <= wb < 2 ^ 31),
    forall (WR : 0 <= W < 2 ^ 64),
    forall (DISJ : wb = rqb ∨ W = 0),
    forall (K : ∀ (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word), munch [(sp + -144 - 4096, sp); (SSTK, SSTK + 512); ( pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 68, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168); ( S + 7160, S + 7168)] m m' → wmono psegs m m' → mem_inv psegs m' → rt_cellsA m' → stk psegs m' lo sp → stk_shz0 psegs m' (sp + -144) 4096 → airA_cells1 m' pv S zah zfh opq adl rqw rqb W → Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (GEO0 : airA_geo sp lo pv S),
    forall (FP0 : airA_fp RNG sp pv S),
    forall (GOT : rw_cells psegs m0 ShadowA.A_SHGOT [C8 (Z_to_bv 64 AddrA.d___asan_shadow_memory_dynamic_address)]),
    forall (SHV : rw_cells psegs m0 AddrA.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)]),
    forall (NSTK : Z.of_nat (nshz (sp + -144 - 4096) 4096) = 512),
    forall (ESTK : shadow_of (sp + -144) = SSTK + 512),
    forall (SKB1 : 2147450880 <= SSTK),
    forall (SKB2 : SSTK + 512 <= 17594333495296),
    forall (N512 : nshz (sp + -144 - 4096) 4096 = 512%nat),
    forall (SHPK : id (SVP + 14 <= SSTK ∨ SSTK + 512 <= SVP)),
    forall (SHSK : id (SVS + 897 <= SSTK ∨ SSTK + 512 <= SVS)),
    forall (ESSTK : id (SSTK = shadow_of (sp + -144 - 4096))),
    forall (LO0 : 0 <= lo),
    forall (SPR : 0 <= sp <= 2 ^ 47),
    forall (PVR : 0 < pv ∧ pv + 112 <= 2 ^ 47),
    forall (SR : 0 < S ∧ S + 7176 <= 2 ^ 47),
    forall (SPS : 0 <= SVP ∧ SVP + 14 <= sp - 4240),
    forall (SSS : 0 <= SVS ∧ SVS + 897 <= sp - 4240),
    forall (SVPB : 2147450880 <= SVP ∧ SVP + 14 <= 17594333495296),
    forall (SVSB : 2147450880 <= SVS ∧ SVS + 897 <= 17594333495296),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512),
    forall (ESVP : id (SVP = pv ≫ 3 + 2147450880)),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (MU : munch [(sp + -144 - 4096, sp); (SSTK, SSTK + 512); ( pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 68, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168)] m m0),
    forall (WM : wmono psegs m m0),
    forall (ST : stk psegs m0 lo (sp + -144)),
    forall (junk : list byte),
    forall (FR : rw_cells psegs m0 (sp + -144) [CB 40 (firstn 40 (firstn 48 (firstn 56 (firstn 64 (firstn 72 (firstn 80 (firstn 88 (firstn 96 (firstn 104 (firstn 112 (firstn 120 (firstn 128 (firstn 136 junk))))))))))))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (TI : rw_cells psegs m0 (pv + 16) [C8 (Z_to_bv 64 tin)]),
    forall (TOZS : rw_cells psegs m0 (pv + 40) [C8 (Z_to_bv 64 tout); C8 (Z_to_bv 64 msg); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq); C4 (Z_to_bv 64 dt)]),
    forall (AD : rw_cells psegs m0 (pv + 96) [C8 (Z_to_bv 64 adl)]),
    forall (RQW : rw_cells psegs m0 (S + 20) [C4 (Z_to_bv 64 rqw)]),
    forall (RQB : rw_cells psegs m0 (S + 64) [C4 (Z_to_bv 64 rqb); C4 (Z_to_bv 64 wb); C4 (Z_to_bv 64 wsz); C4 (Z_to_bv 64 whv); C4 (Z_to_bv 64 wnx)]),
    forall (WIN : rw_cells psegs m0 (S + 88) [C8 (Z_to_bv 64 W)]),
    forall (SB1 : rw_cells psegs m0 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 last); C4 (Z_to_bv 64 wrap)]),
    forall (SB2 : rw_cells psegs m0 (S + 24) [C4 (Z_to_bv 64 hd); C4 (Z_to_bv 64 fl); C4 (Z_to_bv 64 dm)]),
    forall (SB3 : rw_cells psegs m0 (S + 48) [C8 (Z_to_bv 64 tot); C8 (Z_to_bv 64 head)]),
    forall (SB4 : rw_cells psegs m0 (S + 96) [C8 (Z_to_bv 64 hold); C4 (Z_to_bv 64 bits)]),
    forall (SB5 : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (SB6 : rw_cells psegs m0 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SB7 : rw_cells psegs m0 (S + 7160) [C4 (Z_to_bv 64 sane); C4 (Z_to_bv 64 back)]),
    forall (SZP : u8ro psegs m0 SVP (repeat (Z_to_bv 8 0) 14)),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (SZ0 : u8ro psegs m0 SSTK (repeat (Z_to_bv 8 0) 512)),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (Z_to_bv 64 (S + 68))) TEmpty) (Some x7) (TNode TEmpty (Some (Z_to_bv 64 (SVP + 8))) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (Z_to_bv 64 (SVS + 8))) TEmpty) (Some (Z_to_bv 64 wb)) (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some x17) TEmpty) (Some (Z_to_bv 64 (pv + 72))) (TNode TEmpty (Some (Z_to_bv 64 (SVP + 7))) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some x21) TEmpty) (Some (Z_to_bv 64 rqb)) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (-16180))) TEmpty) (Some (Z_to_bv 64 (pv + 64))) (TNode TEmpty (Some (Z_to_bv 64 (SVP + 9))) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some (Z_to_bv 64 (S + 64))) TEmpty) (Some (Z_to_bv 64 (-2))) (TNode TEmpty (Some x28) TEmpty))) (Some (Z_to_bv 64 (sp + -144))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (pv + 56))) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some (Z_to_bv 64 (SVS + 8))) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some x14) (TNode TEmpty (Some x30) TEmpty))))) F (if bv_eqb (Z_to_bv 64 wb) (Z_to_bv 64 rqb) then Z_to_bv 64 (addr! (AddrA.f_inflateReset + 0x1b0)) else Z_to_bv 64 (addr! (AddrA.f_inflateReset + 0x124))) fc None m0 (seg_rom psegs)).
Proof.
    intros MSETF RNG F fc sp lo pv S Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc
       dc nx sane back rqw rqb wb wsz whv wnx W x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
       x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST SI SPV LI RIMG RSTK RPV
       SVP RPVS RS SVS RSS m0 MI RT SSTK WSR AW ZA ZF TI0 TO0 MS0 OP0 AD0 MR RQWR RQBR WBR WR DISJ K GEO0 FP0 GOT SHV
       NSTK ESTK SKB1 SKB2 N512 SHPK SHSK ESSTK LO0 SPR PVR SR SPS SSS SVPB SVSB HN14 HN897 HN512 ESVP ESVS MU WM ST
       junk FR TI TOZS AD RQW RQB WIN SB1 SB2 SB3 SB4 SB5 SB6 SB7 SZP SZS SZ0.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KQ; zify_cond KQ end.
  (* wbits <> reqbits, so the window pointer is NULL: add s5,s11,88 ; srl a1 ; add a3 ; lbu shadow(S + 88) ; bnez ;
     ld a1 = window ; beqz a1 (taken) ; [a1115]: lb a1,0(s3) ; bnez ; lb a3,0(s10) ; lw a1 = reqbits ; bnez a3 ;
     sw a1,0(a5) -> wbits *)
  (*                one step per sentence (one sentence: 2.8 s u) *)
  2: assert (W0 : W = 0) by (destruct DISJ as [DD|DD]; [exfalso; lia| exact DD]).
  2: zstep. 2: zstep. 2: zstep. 2: sh_atx ESVS SVS S (S + 88) 11. 2: sh_rd SZS 11. 2: zstep. 2: zstep. 2: if_false.
  2: zstep. 2: zstep. 2: (brF_t KW; clear KW).
  2: sh_rd SZS 8. 2: zstep. 2: rewrite ?(sxb_small 0) by lia. 2: zstep. 2: if_false. 2: zstep.
  2: rewrite ?(sxb_small 0) by lia.
  2: zstep. 2: rewrite (sx32_small rqb) by lia. 2: zstep. 2: if_false.
  2: (unhide SM; unhide SST; unhide SPV).
  (*                the wbits store with the shadow facts and the pv-based cells hidden (1.9 s u), carried after *)
  2: (lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        pose proof (munch_refl [(S + 68, S + 72)] mc) as MUW; pose proof (wmono_refl psegs mc) as WMW end;
      hide SZP; hide SZS; hide SZ0; hide TI; hide TOZS; hide AD).
  2: zstep.
  2: (unhide PVM; unhide PVA;
      retr8 SZP MUW WMW; retr8 SZS MUW WMW; retr8 SZ0 MUW WMW; retr1 TI MUW WMW; retr1 TOZS MUW WMW; retr1 AD MUW WMW;
      clear MUW WMW; hide PVM; hide PVA).
  2: (hide SM; hide SST; hide SPV).
  (* wbits = reqbits: already at [a1115] *)
  1: (assert (EWB : wb = rqb) by lia; subst wb).
  (* both paths at [a1115]: the tail *)
  all: replace (sp + -144) with (sp - 144) in * by lia.
  all: sh_back ESVP SVP pv (pv + 64) 8; sh_back ESVP SVP pv (pv + 72) 9; sh_back ESVP SVP pv (pv + 56) 7.
  (* a6: the register holds the constant as Z_to_bv 64 (-16180); the tail names the word *)
  all: replace (Z_to_bv 64 (-16180)) with (Z_to_bv 64 18446744073709535436) by (apply bv_eq; vm_compute; reflexivity).
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZPf : shz0 psegs mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZSf : shz0 psegs mm S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mm)
      by (apply (rt_cellsA_eq_on m mm RT); intros xx Hxx; apply MU; cbn [outside];
          unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SKB1 S0 SI; lia);
    assert (SZ0f : stk_shz0 psegs mm (sp - 144) 4096)
      by (unfold stk_shz0, shz0; rewrite N512; unfold id in ESSTK; rewrite <- ESSTK; exact SZ0);
    pose proof (A_uwbodyF.asan_win_wmono m mm (pv + 40) 16 AW WM) as AWf
  end.
  all: eapply (airA_tail_ok MSETF RNG F fc sp lo pv S Q _ _ tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head
                 hold bits lc dc nx sane back rqw rqb wsz whv wnx W);
    [ exact GEO0 | exact FP0 | exact ST | exact MI | exact RT1 | exact SZ0f | exact WSR | exact FR
    | refine (conj TI (conj TOZS (conj AD (conj SZPf (conj AWf (conj _ (conj RQW (conj RQB (conj WIN SZSf)))))))));
      refine (conj SB1 (conj SB2 (conj SB3 (conj SB4 (conj SB5 (conj SB6 SB7))))))
    | unfold airA_vals; repeat split; lia
    | ].
  all: intros m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU' WM' MI' RT' ST'' SZ' C1.
  all: eapply K; [ | exact (wmono_trans psegs _ _ _ WM WM') | exact MI' | exact RT' | exact ST'' | exact SZ' | exact C1 ].
  all: eapply munch_trans; [exact MU|]; eapply munch_weaken; [| exact MU'];
       unfold sub_fp; intros xx Hxx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; cbn [outside] in *;
       destruct Hxx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & _);
       unfold id in ESSTK; repeat split; try exact I;
       clear - H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 ESSTK ESTK; lia.
Qed.

Lemma airA_ok : airA.
Proof.
  unfold airA.
  intros MSETF RNG F fc sp lo pv S Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx
    sane back rqw rqb wb wsz whv wnx W
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT SZ0 WSR CELLS VALS DISJ K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct CELLS as (TI & TOZS & AD & SZP & AW & S0C & RQW & RQB & WIN & SZS).
  destruct S0C as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
  destruct VALS as (ZA & ZF & TI0 & TO0 & MS0 & OP0 & AD0 & MR & RQWR & RQBR & WBR & WR).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IR in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  (* the memset stack window's shadow, as an atom SSTK with its 512 bytes (the tail's memset needs it unchanged) *)
  destruct (shStkF 144 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  assert (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat) by lia.
  unfold stk_shz0, shz0 in SZ0. rewrite N512 in SZ0.
  pose proof (sh_apart_stkF 144 pv 112 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - PVA LO; lia)) as SHPK.
  pose proof (sh_apart_stkF 144 S 7176 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - SST LO; lia)) as SHSK.
  rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SHPK.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SHSK.
  change (Z.of_nat (Z.to_nat (112 / 8))) with 14 in SHPK. change (Z.of_nat (Z.to_nat (7176 / 8))) with 897 in SHSK.
  set (SSTK := shadow_of (sp - 144 - 4096)) in *.
  assert (ESSTK : id (SSTK = shadow_of (sp - 144 - 4096))) by reflexivity. clearbody SSTK.
  rewrite ESTK in K.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, SHPK, SHSK |- *. unfold SHB in SZP, SZS, RPVS, RSS, SHPK, SHSK, SHV |- *.
  change (7176 / 8) with 897 in RSS.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  (* the shadow blocks lie in the shadow region, so a store into the state leaves them alone *)
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 144 - 4096, sp); (SSTK, SSTK + 512); (pv + 16, pv + 24); (pv + 40, pv + 56);
                          (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
                          (S + 48, S + 64); (S + 68, S + 84); (S + 96, S + 108); (S + 120, S + 136);
                          (S + 160, S + 168); (S + 7160, S + 7168)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  hide SHPK. hide SHSK.
  (*           (         's fix       ): MU is the statement's munch list and CONTAINS the cell ranges, so the saves'
     cells are carried over a fresh pair over the frame only *)
  pose proof (munch_refl [(sp - 144, sp)] m) as MUF. pose proof (wmono_refl psegs m) as WMF.
  (* PROLOGUE: the frame, the 13 saves (apart from the strm and the state), li a2,-2 ; beqz a0 *)
  zstep. carve_frame 144%nat ST.
  hide TI. hide TOZS. hide AD. hide RQW. hide RQB. hide WIN. hide SB1. hide SB2. hide SB3. hide SB4. hide SB5. hide SB6. hide SB7.
  hide SZP. hide SZS. hide SZ0.   (*                the three shadow facts too (retr8) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  retr1 TI MUF WMF. retr1 TOZS MUF WMF. retr1 AD MUF WMF. retr1 RQW MUF WMF. retr1 RQB MUF WMF. retr1 WIN MUF WMF.
  retr1 SB1 MUF WMF. retr1 SB2 MUF WMF. retr1 SB3 MUF WMF. retr1 SB4 MUF WMF. retr1 SB5 MUF WMF. retr1 SB6 MUF WMF. retr1 SB7 MUF WMF.
  retr8 SZP MUF WMF. retr8 SZS MUF WMF. retr8 SZ0 MUF WMF.
  clear MUF WMF.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  zstep. zstep. brF_f K0. clear K0.
  (* inflateStateCheck, as in airA_fr_ok *)
  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (mode_chk mode) by lia. brF_f K5. clear K5.
  (* lbu a1,0(s9) ; bnez ; ld s11 = state *)
  zstep. zstep. if_false. zstep.
  (* add a5,s11,68 ; srl s10 ; add s10 ; lb shadow(S + 68) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 68) 8. sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. if_false.
  (* add s4,s11,64 ; srl s3 ; add s3 ; lb a3 = shadow(S + 64) ; lw a1 = wbits ; bnez a3 ; lw a3 = reqbits ; beq a1,a3 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 64) 8. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. rewrite (sx32_small wb) by lia. zstep. if_false. zstep. rewrite (sx32_small rqb) by lia.
  zstep.
  exact (airA_okB MSETF RNG F fc sp lo pv S Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold
     bits lc dc nx sane back rqw rqb wb wsz whv wnx W x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
     x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA PI S0 S8 SM SST SI SPV LI RIMG RSTK
     RPV SVP RPVS RS SVS RSS m0 MI RT SSTK WSR AW ZA ZF TI0 TO0 MS0 OP0 AD0 MR RQWR RQBR WBR WR DISJ K GEO0 FP0 GOT
     SHV NSTK ESTK SKB1 SKB2 N512 SHPK SHSK ESSTK LO0 SPR PVR SR SPS SSS SVPB SVSB HN14 HN897 HN512 ESVP ESVS MU WM ST
     junk FR TI TOZS AD RQW RQB WIN SB1 SB2 SB3 SB4 SB5 SB6 SB7 SZP SZS SZ0).
Qed.

(** [airA_zf]: back from the zfree hook: window := NULL, wbits := reqbits, then the tail *)
Lemma airA_zf_ok : airA_zf.
Proof.
  unfold airA_zf.
  intros MSETF RNG F fc sp lo pv S Q m jk tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc
    nx sane back rqw rqb wb wsz whv wnx W
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
    GEO FP ST MI RT SZ0 WSR FR CELLS VALS K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct CELLS as (TI & TOZS & AD & SZP & AW & S0C & RQW & RQB & WIN & SZS).
  destruct S0C as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7).
  destruct VALS as (ZA & ZF & TI0 & TO0 & MS0 & OP0 & AD0 & MR & RQWR & RQBR & WBR & WR).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_IR, A_IR_RA_ZF, A_IR_K, airA_frame in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  destruct (shStkF 144 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  assert (N512 : nshz (sp - 144 - 4096) 4096 = 512%nat) by lia.
  unfold stk_shz0, shz0 in SZ0. rewrite N512 in SZ0.
  pose proof (sh_apart_stkF 144 pv 112 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - PVA LO; lia)) as SHPK.
  pose proof (sh_apart_stkF 144 S 7176 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - SST LO; lia)) as SHSK.
  rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SHPK.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SHSK.
  change (Z.of_nat (Z.to_nat (112 / 8))) with 14 in SHPK. change (Z.of_nat (Z.to_nat (7176 / 8))) with 897 in SHSK.
  set (SSTK := shadow_of (sp - 144 - 4096)) in *.
  assert (ESSTK : id (SSTK = shadow_of (sp - 144 - 4096))) by reflexivity. clearbody SSTK.
  rewrite ESTK in K.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl) in SZP.
  rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl) in SZS.
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, SHPK, SHSK, FR |- *.
  unfold SHB in SZP, SZS, RPVS, RSS, SHPK, SHSK, SHV, FR |- *.
  change (7176 / 8) with 897 in RSS.
  (* the shadow blocks lie in the shadow region, so a store into the state leaves them alone *)
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 4240)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  (* the shadow registers, as offsets of the two shadow atoms *)
  sh_atx ESVP SVP pv (pv + 64) 8. sh_atx ESVP SVP pv (pv + 72) 9. sh_atx ESVP SVP pv (pv + 56) 7.
  sh_atx ESVS SVS S (S + 64) 8.
  pose proof (munch_refl [(sp - 144 - 4096, sp); (SSTK, SSTK + 512); (pv + 16, pv + 24); (pv + 40, pv + 56);
                          (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
                          (S + 48, S + 64); (S + 68, S + 84); (S + 88, S + 108); (S + 120, S + 136);
                          (S + 160, S + 168); (S + 7160, S + 7168)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  hide SHPK. hide SHSK.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  (* ld a0,8(sp) (the window field's shadow address) ; lbu a0,0(a0) ; bnez ; sd zero,0(s5) -> window *)
  zstep. sh_atx ESVS SVS S (S + 88) 11. sh_rd SZS 11. zstep. zstep. if_false.
  (*                the two state stores (window, wbits) with the pv-based cells and two unread shadow facts hidden
     (1.9 s u each with every fact visible), carried once after the second over a pair made here *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (munch_refl [(S + 88, S + 96); (S + 68, S + 72)] mc) as MUZ; pose proof (wmono_refl psegs mc) as WMZ end.
  hide TI. hide TOZS. hide AD. hide SZP. hide SZ0.
  unhide SM. unhide SST. unhide SPV. zstep. hide SM. hide SST. hide SPV.
  (* ld a0,32(sp) ; li a2,-2 ; ld a6,24(sp) ; ld a5,16(sp) *)
  zstep. zstep. zstep. zstep.
  (* [a1115]: lb a1,0(s3) ; bnez ; lb a3,0(s10) ; lw a1 = reqbits ; bnez a3 ; sw a1,0(a5) -> wbits *)
  sh_rd SZS 8. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep. rewrite ?(sxb_small 0) by lia.
  zstep. rewrite (sx32_small rqb) by lia. zstep. if_false.
  unhide SM. unhide SST. unhide SPV. zstep.
  unhide PVM. unhide PVA.
  retr1 TI MUZ WMZ. retr1 TOZS MUZ WMZ. retr1 AD MUZ WMZ. retr8 SZP MUZ WMZ. retr8 SZ0 MUZ WMZ. clear MUZ WMZ.
  hide PVM. hide PVA.
  hide SM. hide SST. hide SPV.
  (* at [a1115]: the frame's first 40 bytes as scratch, then the tail *)
  lazymatch type of FR with
  | rw_cells _ ?mm ?A (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?post) =>
      pose proof (rw_cells_merge psegs mm A [] [c1; c2; c3; c4; c5] post FR) as FRm;
      cbn [app cells_size csize Nat.add] in FRm
  end.
  sh_back ESVP SVP pv (pv + 64) 8. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVP SVP pv (pv + 56) 7.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZPf : shz0 psegs mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112 PV8 ltac:(clear - PV0; lia) eq_refl eq_refl); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZSf : shz0 psegs mm S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176 S8 ltac:(clear - S0; lia) eq_refl eq_refl); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mm)
      by (apply (rt_cellsA_eq_on m mm RT); intros xx Hxx; apply MU; cbn [outside];
          unhide PVM; unhide SM; repeat split; try exact I; clear - Hxx PI LI LO SKB1 S0 SI; lia);
    assert (SZ0f : stk_shz0 psegs mm (sp - 144) 4096)
      by (unfold stk_shz0, shz0; rewrite N512; unfold id in ESSTK; rewrite <- ESSTK; exact SZ0);
    pose proof (A_uwbodyF.asan_win_wmono m mm (pv + 40) 16 AW WM) as AWf
  end.
  eapply (airA_tail_ok MSETF RNG F fc sp lo pv S Q _ _ tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head
            hold bits lc dc nx sane back rqw rqb wsz whv wnx 0);
    [ exact GEO0 | exact FP0 | exact ST | exact MI | exact RT1 | exact SZ0f | exact WSR | exact FRm
    | refine (conj TI (conj TOZS (conj AD (conj SZPf (conj AWf (conj _ (conj RQW (conj RQB (conj WIN SZSf)))))))));
      refine (conj SB1 (conj SB2 (conj SB3 (conj SB4 (conj SB5 (conj SB6 SB7))))))
    | unfold airA_vals; repeat split; lia
    | ].
  intros m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU' WM' MI' RT' ST'' SZ' C1.
  eapply K; [ | exact (wmono_trans psegs _ _ _ WM WM') | exact MI' | exact RT' | exact ST'' | exact SZ' | exact C1 ].
  eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU'].
  unfold sub_fp. intros xx Hxx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK. cbn [outside] in *.
  destruct Hxx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & _).
  unfold id in ESSTK. repeat split; try exact I.
  all: clear - H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 ESSTK ESTK; lia.
Qed.
End Walk.
