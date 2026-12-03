(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zlib_iface Zh_kit Z_ikit Z_ireset2 Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zf_isync_defs Zf_iresetG Zf_isync_srch.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* a literal branch taken / not taken (no `if` is left when the stepper folded it) *)
Local Ltac bt := first [ br_true | idtac ].
Local Ltac bf := first [ br_false | idtac ].

(* ---- S2: E -> G ---- *)

Lemma isy_in : forall (S As : Z) (ni ain ti no ao to : Z) (p1 p2 : list byte)
    (wmsg wopq wdt : word) (p3 : list byte) (wad wrs : word) (inb : list byte) (h : Z)
    (ra sp' gp tp t0 t1 t2 s0 s1 a2 a3 a4 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m S (irg_strm As ni ain ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs) ->
  bytes_at psegs m ni inb -> Z.of_nat (length inb) = ain ->
  0 <= ni -> ni + ain < 2^63 -> 0 <= ain < 2^31 -> 0 <= h <= 4 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0' a4' a5' a6' a7',
      ms' = MS (mkR ra sp' gp tp t0' t1 t2 s0 s1 (wz S) (wz (fst (syncsearch_loop (bz8 inb) h 0))) (wz ni)
                   (wz (snd (syncsearch_loop (bz8 inb) h 0))) a4' a5' a6' a7'
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz ZF_ISY_G) fc None m (seg_rom psegs))
    (MS (mkR ra sp' gp tp t0 t1 t2 s0 s1 (wz S) (wz h) a2 a3 a4 (wz ain) a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZF_ISY_E) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros ZS BY HL Rni Rni2 RA Rh MI.
  unfold irg_strm, zs_pub in ZS. cbn [app] in ZS. unfold MallocRep.wz in ZS.
  unfold ZF_ISY_E, ZF_ISY_G.
  (* ld a2,0(a0) ; li a3,0 ; beqz a5 *)
  do 3 zs. br_cases KA.
  - (* avail_in = 0 *)
    destruct inb as [|c inb]; [|cbn [length] in HL; lia].
    change (bz8 []) with (@nil Z). rewrite ssl_nil. cbn [fst snd].
    apply evt_done. do 5 eexists. zreg_eq.
  - (* sext.w a4,a1 ; li a6,3 ; bltu a6,a4 *)
    do 3 zs. br_cases KB.
    + (* have = 4 *)
      rewrite ssl_full by lia. cbn [fst snd].
      apply evt_done. do 5 eexists. zreg_eq.
    + (* li a3,0 ; li a4,0 ; sll a5 ; srl a5 ; li a6,4 ; the loop *)
      do 5 zs. rewrite ?(land32_id ain) by lia.
      eapply evt_mono.
      { eapply evt_eq;
          [| eapply (isy_s2_loop inb) with (p := ni) (idx := 0) (n := ain) (got := h);
             [ replace (ni + 0) with ni by lia; exact BY
             | intros E; subst inb; cbn [length] in HL; lia
             | lia | lia | lia | lia | lia | lia | exact MI ]].
        zreg_eq. }
      intros ms' (t0' & a7' & ->). unfold ZF_ISY_G. do 5 eexists. zreg_eq.
Qed.

(* ---- S3, S5, S6: G -> return ---- *)

(* [the state a successful sync leaves (flags 0): the reset state with flags restored, wrap 5 & ~4, mode TYPE] *)
Definition isy_sF (s : inflate_state) : inflate_state :=
  iset_mode (iset_wrap (iset_flags (irg_st (iset_have s 4)) 0) 1) TYPE.

Lemma isy_cmt : forall (L : ilay) (s : inflate_state) (lo : Z) (ni ain ti no ao to : Z) (p1 p2 : list byte)
    (wmsg wopq wdt : word) (p3 : list byte) (wad wrs : word) (got len : Z) (j0 jb : list byte) (f5 f4 f3 f2 f1 f0 fra : word)
    (ra sp gp tp t0 t1 t2 s0 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -64) (isy_frame j0 jb f5 f4 f3 f2 f1 f0 fra) ->
  stk psegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - 96 -> 0x5c000 <= lo ->
  rw_cells psegs m (il_S L) (irg_strm (il_As L) ni ain ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs) ->
  isA m L s -> isT m L s ->
  HEAD <= is_mode s <= SYNC -> is_wbits s = 15 -> is_flags s = 0 ->
  0 <= got <= 4 -> 0 <= len <= ain -> ain < 2^31 -> 0 <= ni -> ni + ain < 2^63 -> 0 <= ti -> ti + ain < 2^63 ->
  bv_unsigned sp <= il_S L -> il_S L + 112 < 2^63 -> 0 < il_As L -> il_As L + 7176 <= lo ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
      (got <> 4
       /\ isy_retm (-3) (isy_W L lo sp) lo fra sp gp tp f0 f1 f2 f3 f4 f5 s6 s7 s8 s9 s10 s11 F fc m m' ms'
       /\ rw_cells psegs m' (il_S L) (irg_strm (il_As L) (ni + len) (ain - len) (ti + len) no ao to p1 p2 wmsg wopq wdt p3 wad wrs))
      \/ (got = 4
          /\ isy_retm 0 (isy_W L lo sp) lo fra sp gp tp f0 f1 f2 f3 f4 f5 s6 s7 s8 s9 s10 s11 F fc m m' ms'
          /\ rw_cells psegs m' (il_S L)
               (irg_strm (il_As L) (ni + len) (ain - len) (ti + len) no ao to p1 p2 (wz 0) wopq (wz 0) p3 (wz 1) wrs)
          /\ isA m' L (isy_sF s) /\ isT m' L (isy_sF s)))
    (MS (mkR ra (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 (wz (il_As L)) (wz (il_S L)) (wz got) (wz ni) (wz len) a4 a5 a6 a7
             (wz 16191) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZF_ISY_G) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZS GA GT RM WB FL Rg Rl RA Rni Rni2 Rti Rti2 SPS S63 As0 As1 MI.
  pose proof (munch_refl (isy_W L lo sp) m) as MU. unfold isy_W in MU. pose proof (wmono_refl psegs m) as WM.
  unfold irg_strm, zs_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE, MallocRep.wz in ZS.
  open_isA GA. rewrite FL, WB in GA. open_isT GT. unfold HEAD, SYNC in RM. unfold isy_frame in FR.
  assert (E64 : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  unfold ZF_ISY_G.
  (* 0x1f0b8: have ; avail_in - len ; next_in + len ; total_in + len ; the three stores ; bne a1,a3 *)
  do 7 zs. rewrite ?(land32_id len) by lia.
  do 6 zs. zs. br_cases KG.
  - (* have <> 4: 0x1f120, a1 = -3, the epilogue *)
    do 2 zs. do 8 zs. release_frame FR STK (bv_unsigned sp). do 2 zs.
    apply evt_done. eexists. left. split; [lia|]. split.
    + unfold isy_retm. do 15 eexists. split; [reflexivity|].
      split; [apply bv_eq; vm_compute; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
    + unfold irg_strm, zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS.
  - (* have = 4: flags, total_out, s0 = strm, the call of inflateReset *)
    assert (G4 : got = 4) by lia. subst got.
    do 4 zs.
    eapply evt_cut.
    { eapply (iresetG_spec L (iset_have s 4) lo (ni + len) (ain - len) (ti + len) no ao to p1 p2 wmsg wopq wdt p3 wad wrs);
        [ rewrite E64; exact STK | rewrite E64; lia | exact LO2
        | unfold irg_strm, zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS
        | unfold isA, isA_cells; ired; rewrite ?FL, ?WB; exact GA
        | exists padT; unfold isT_cells; ired; exact GT
        | ired; unfold HEAD, SYNC; lia | ired; exact WB
        | rewrite E64; lia | exact S63 | exact As0 | exact As1 | eassumption ]. }
    intros ms' PO. unfold iresetG_post in PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUc & WMc & MIc & STK' & ZS' & GA' & GT').
    rewrite E64 in *. clear ZS GA GT STK.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m' MUc WMc end. clear MUc WMc.
    replace (ret_pc (wz 127232)) with (wz 127232) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    unfold irg_strm, zs_pub in ZS'. cbn [app] in ZS'. unfold Z_ZCALLOC, Z_ZCFREE, MallocRep.wz in ZS'.
    open_isA GA'. unfold irg_st in GA'. ired_in GA'. rewrite WB in GA'.
    destruct GT' as (padT' & GT'). unfold isT_cells, irg_st in GT'. ired_in GT'.
    (* 0x1f100: total_in, total_out, flags restored ; flags <> -1 ; wrap & ~4 ; wbits <> 0 ; mode = TYPE *)
    do 4 zs. zs. bf.
    do 3 zs. do 2 zs. zs. bt.
    do 2 zs.
    (* 0x1f160: the epilogue *)
    do 8 zs. release_frame FR STK' (bv_unsigned sp). do 2 zs.
    apply evt_done. eexists. right. split; [reflexivity|]. split; [|split; [|split]].
    + unfold isy_retm. do 15 eexists. split; [reflexivity|].
      split; [apply bv_eq; vm_compute; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK'].
    + unfold irg_strm, zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS'.
    + unfold isA, isA_cells, isy_sF, irg_st. ired. rewrite ?WB. exact GA'.
    + exists padT'. unfold isT_cells, isy_sF, irg_st. ired. exact GT'.
Qed.
