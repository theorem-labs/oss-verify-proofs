(*                      (                     ; api r2         , ASan pin         , lps         ): THE r2 PORT of the
   11-15         D17b/DUA/Sp/A_copyZA.v (replay-free by grep -c), relabelled by           's                     (log:
                                                                         -> tramp_alloc_raw_malloc, __wrap_malloc ->
   __interceptor_trampoline_malloc) and               Symbol plus offset only. r2 CHANGES (read from the r2 ASan listing,
   arm 12 target_run+0xd10 .. +0xdac, the same code shape as 11-15;          's A_A12_head.dcA_cap / dcA_malj / dcA_mal /
   dcA_link are the r2 instances):
   - the register file of the four machine pieces and of the post: V in s10 (11-15: s11), the shadow base in s6 (11-15:
     s8); the words the pieces carry as they come are renamed accordingly (x24 / x27 now variables, x22 / x26 fixed);
   - the frame slot holding V + 176 is 496(s1) (11-15: 472); the live-cap constant at 264(s1) is ASpFrame.A_ZCAP_80 (the
     11-15 hex literal, the same value);
   - ZL drops the 11-15 premise p + 128 <= S1 (r2's dcA_link reads no frame word after the node's stores).
   Every other line is the 11-15 text. *)
(*        (G2 piece 4), SPECULATIVE (stands on A_zinlA, whose statement is at            for freezing; the owner of
   this text is asked of the     ,                    proposed       ).

   Orig/DUA/Sp/A_copyZA: THE INLINED dsl_zalloc(112) OF THE ORIGINAL's COPY ARMS (arm 12 def_copy at target_run
   + 0xd10, arm 23 inf_copy at + 0x18ac: the same code), AS ONE STATEMENT OF THE MODEL's dsl_zalloc: the live cap,
   the malloc (AMalloc_iface.AI_malloc at the trampoline), __asan_memset (CalleeF6a.asan_memset_run6aF) and the
   link's four stores, stitched to the arm's FOUR machine pieces, which are HYPOTHESES here (ZC: the cap's head;
   ZJ:                     's one jump; ZM: back from malloc; ZL: back from the memset, the link, the next call's
   arguments). Built instances:       's A12_segA.dcA_cap / dcA_malj / dcA_mal / dcA_link,       's A23_segA.icA_cap
   / icA_mal / icA_link. The memory side is A_zinlA's raw layer, cited: this text states no memory fact of its own.
   THE POST (copyz_postA): refused (the live cap): the same memory, footprint and states, the machine at the
   refusal's exit; granted: A_zinlA.zinl_rawA at the site's sp, the model state A_zallocA.zgrantA, the machine at
   the next call's entry with a0 = s3 = the payload, a1 = s2 = the word the site was entered with.
   No Admitted, no axiom, no Parameter. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ASpFrame.   (* r2: A_ZCAP_80 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeF6a ImplA ImplAKit Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA A_zinlA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation zgrantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
Local Notation wz z := (Z_to_bv 64 z).

Section CopyZA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variable RESV : list (Z * Z).

  (** V's arena and live words out of its record (offsets 176 and 184) *)
  Lemma vat_arena_liveA : forall (m : mem) (vA : Z) (v : vmc), VAT psegs m vA v ->
    rw_cells psegs m (vA + 176) [C8 (wz (mv_arena v))] /\ rw_cells psegs m (vA + 184) [C8 (wz (mv_live v))].
  Proof.
    intros m vA v V. unfold VAT, vcells in V.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m vA (vcells_lo v) _) V)
      as [VLO _].
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m vA
                         (firstn 25 (vcells_lo v)) (skipn 25 (vcells_lo v))) VLO) as [_ T].
    change (Z.of_nat (cells_size (firstn 25 (vcells_lo v)))) with 176 in T.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (vA + 176)
                         [C8 (wz (mv_arena v))] [C8 (wz (mv_live v))]) T) as [T1 T2].
    change (Z.of_nat (cells_size [C8 (wz (mv_arena v))])) with 8 in T2.
    replace (vA + 176 + 8) with (vA + 184) in T2 by lia.
    split; [exact T1| exact T2].
  Qed.

  Section Site.
    (** the site's code points: [zc] the site's head (the live cap's load), [exitpc] where the refusal goes,
        [rmal] / [rmset] the return addresses of the malloc and the memset calls, [cb] / [ent] the return address
        and the entry of the call the link's piece ends in *)
    Variables (zc exitpc rmal rmset cb ent : Z).
    Hypothesis RM2 : 4096 <= rmal < 2 ^ 64 /\ rmal <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC.
    (** THE FOUR MACHINE PIECES, in the r2 register file (sp = s1 = S1, s6 = SHB at the link, s10 = V).
        ZC: s2 = the entry's a0 ; used + [S1 + 264] against the cap: over 4 MiB -> the refusal's exit |
        a0 = 128 ; jal tramp_alloc_raw_malloc *)
    Hypothesis ZC : forall (FR : bvmap 5 word) (fc : bv 32) (S1 vA : Z)
        (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (used : Z) (wv : word)
        (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      0 <= used < 2 ^ 62 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= vA -> vA + 648 <= 2 ^ 47 ->
      rw_cells psegs m (vA + 184) [C8 (wz used)] ->
      rw_cells psegs m (S1 + 264) [C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ASpFrame.A_ZCAP_80)] ->
      rng RNG (vA + 184) 8 -> rng RNG (S1 + 264) 8 ->
      (4194304 < used + 128 -> forall y10 y11 y12 : word,
         evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                   wv x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                              FR (wz exitpc) fc None m (seg_rom psegs))) ->
      (used + 128 <= 4194304 -> forall y11 y12 : word,
         evtF psegs RNG Q (MS (mkR (wz rmal) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz 128) y11 y12 x13 x14
                                   x15 x16 x17 wv x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                              FR (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs))) ->
      evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) wv x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           FR (wz zc) fc None m (seg_rom psegs)).
    (** ZJ:                      is one jump to the interceptor's trampoline [a1115] (ABase.AMALLOC_SYM) *)
    Hypothesis ZJ : forall (FR : bvmap 5 word) (fc : bv 32)
        (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
        (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
         x31 : word),
      evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrA.f___interceptor_trampoline_malloc) fc None m (seg_rom psegs)) ->
      evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs)).
    (** ZM: back from malloc (a0 = p): p = 0 -> the exit | s3 = p ; __asan_memset(p, 0, 128) *)
    Hypothesis ZM : forall (FR : bvmap 5 word) (fc : bv 32) (S1 vA : Z)
        (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z)
        (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      0 <= p < 2 ^ 64 ->
      (p = 0 ->
         evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                                   x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                              FR (wz exitpc) fc None m (seg_rom psegs))) ->
      (p <> 0 ->
         evtF psegs RNG Q (MS (mkR (wz rmset) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) (wz 0) (wz 128)
                                   x13 x14 x15 x16 x17 x18 (wz p) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                              FR (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
      evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           FR (ret_pc (wz rmal)) fc None m (seg_rom psegs)).
    (** ZL: back from the memset (s3 = p, s2 = the entry's word): the node's header behind its two shadow checks,
        V's list head and used bytes ; d = p + 16 ; the next call with a0 = s3 = d, a1 = s2 *)
    Hypothesis ZL : forall (FR : bvmap 5 word) (fc : bv 32) (S1 vA : Z)
        (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p used : Z) (hd n0 n1 wv : word)
        (y1 x3 x4 x5 x6 x7 x8 y10 y11 x12 x13 x14 x15 x16 x17 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      amem_rng p 128 -> 0 <= used < 2 ^ 62 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= vA -> vA + 648 <= 2 ^ 47 ->
      mem_inv psegs m ->
      u8ro psegs m (Z.shiftr p 3 + SHB) [Z_to_bv 8 0] ->
      u8ro psegs m (Z.shiftr (p + 8) 3 + SHB) [Z_to_bv 8 0] ->
      rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
      rw_cells psegs m (vA + 176) [C8 hd] -> rw_cells psegs m (vA + 184) [C8 (wz used)] ->
      rw_cells psegs m p [C8 n0] -> rw_cells psegs m (p + 8) [C8 n1] ->
      (p + 16 <= vA + 176 \/ vA + 192 <= p) ->
      rng RNG (Z.shiftr p 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 8) 3 + SHB) 1 -> rng RNG (S1 + 496) 8 ->
      rng RNG (vA + 176) 8 -> rng RNG (vA + 184) 8 -> rng RNG p 8 -> rng RNG (p + 8) 8 ->
      (forall m' : mem, munch [(p, p + 16); (vA + 176, vA + 192)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
         rw_cells psegs m' p [C8 hd] -> rw_cells psegs m' (p + 8) [C8 (wz 128)] ->
         rw_cells psegs m' (vA + 176) [C8 (wz p)] -> rw_cells psegs m' (vA + 184) [C8 (wz (used + 128))] ->
         evtF psegs RNG Q (MS (mkR (wz cb) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 16)) wv x12 x13 x14
                                   x15 x16 x17 wv (wz (p + 16)) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                              FR (wz ent) fc None m' (seg_rom psegs))) ->
      evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                                wv (wz p) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           FR (ret_pc (wz rmset)) fc None m (seg_rom psegs)).

    (** THE POST. [r] = (granted?, d') of the model's dsl_zalloc *)
    Definition copyz_postA (L : alayout) (RNG : footprint) (S1 vA lo : Z) (v : vmc) (d : DS) (s : PStateA)
        (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
        (wv y1 x3 x5 x6 x7 x8 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word)
        : bool * DS -> PStateA -> footprint -> machine_state -> Prop :=
      fun r s' RNG' ms' =>
        fp_le RNG RNG'
        /\ match r with
           | (false, d') =>
               4194304 < mv_live v + 128 /\ d' = d /\ s' = s /\ RNG' = RNG
               /\ exists y10 y11 y12 : word,
                    ms' = MS (mkR y1 (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) y10 y11 y12 x13 x14 x15 x16 x17
                                  wv x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                             FR (wz exitpc) fc None m (seg_rom psegs)
           | (true, d') =>
               exists (p : aptrA) (A : Z) (m' : mem) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
                 d' = zgrantA d p 128
                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_rawA AI L RNG' S1 vA 112 lo v s s' LB m m' p A
                 /\ ms' = MS (mkR (wz cb) (wz S1) x3 (wz RATP_A) t0 t1 t2 x8 (wz S1) (wz (A + 16)) wv a2 a3 a4 a5 a6 a7
                                  wv (wz (A + 16)) x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 t3 t4 t5 t6)
                             FR (wz ent) fc None m' (seg_rom psegs)
           end.

    (** THE SITE: from A_zinlA's raw entry at the site's sp (= s1), the two frame words the site loads (the cap
        constant at 264, the address of V.arena at 496 (r2; 11-15: 472)), target_run's record at the site's memory and
        the trace's row (A_zinlA.zinl_unwA's premises) *)
    Lemma copyz_siteA : forall (L : alayout) (RNG : footprint) (S1 vA lo : Z) (v : vmc) (d : DS) (s : PStateA)
        (LB : list ablock) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
        (wv y1 x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA AI L RNG S1 vA 112 lo v d s LB m ->
      S1 + 704 <= 2 ^ 47 -> S1 + 672 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
      rw_cells psegs m (S1 + 264) [C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ASpFrame.A_ZCAP_80)] ->
      rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] ->
      trrec_okA L m S1 (bv_unsigned x8) ->
      In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC :: rmal
            :: (if bv_unsigned x8 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L
                then [A_MAIN_TR_RA] else []))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N 112) d) s
        (copyz_postA L RNG S1 vA lo v d s LB m FR fc wv y1 x3 x5 x6 x7 x8 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25
           x27 x28 x29 x30 x31)
        (MS (mkR y1 (wz S1) x3 (wz RATP_A) x5 x6 x7 x8 (wz S1) wv x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
            FR (wz zc) fc None m (seg_rom psegs)).
    Proof.
      intros until x31. intros PRE S47 S1T C264 C496 TR UTR RV.
      pose proof PRE as (V & WF & AL & LIVE & LR & NR & HA & VF & VR & MI & ST & LOA & LOS & SP16 & STOP & RT & SZV & SZS
                         & FSTK & FIMG & FV & FVS).
      pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
      pose proof RM2 as (RM0 & RMP).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in LOS.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
        as (_ & _ & TOP47 & _ & _ & _ & _ & _).
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption). assert (S0 : 0 <= S1) by lia.
      pose proof (vat_arena_liveA m vA v V) as (CVA & CVL).
      assert (VB : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in VR; lia).
      assert (RVL : rng RNG (vA + 184) 8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FV| unfold VSIZE; lia| unfold VSIZE; lia]).
      assert (R264 : rng RNG (S1 + 264) 8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
      (* the unwinder's premise of the malloc call *)
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_unwA L RNG m S1 lo rmal x8
                  ltac:(lia) ltac:(lia) TR FSTK UTR) as (S0NE & tr & UNW).
      (* the model's head: getD, then the two caps *)
      unfold DslPrimD.dsl_zalloc.
      change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
      change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
      cbv beta zeta.
      destruct (N.ltb_spec 65536 (Z.to_N 112)) as [NBIG|NOK].
      { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
      destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N 112))) as [LBIG|LOK].
      - (* the live cap is exceeded: the refusal's exit, nothing written *)
        assert (LB2 : 4194304 < mv_live v + 128)
          by (apply N2Z.inj_lt in LBIG; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LBIG by lia; cbn in LBIG; lia).
        cbv beta iota.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply (ZC FR fc S1 vA _ RNG m (mv_live v) wv);
          [ lia | exact S0 | lia | lia | lia | exact CVL | exact C264 | exact RVL | exact R264
          | intros GT y10 y11 y12 | intros LE; exfalso; lia ].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_retD.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        unfold copyz_postA. cbv beta iota.
        split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl|].
        split; [exact LB2|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        exists y10, y11, y12. reflexivity.
      - (* the grant path *)
        assert (LOK2 : mv_live v + 128 <= 4194304)
          by (apply N2Z.inj_le in LOK; rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia; cbn in LOK; lia).
        cbv beta iota.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply (ZC FR fc S1 vA _ RNG m (mv_live v) wv);
          [ lia | exact S0 | lia | lia | lia | exact CVL | exact C264 | exact RVL | exact R264
          | intros GT; exfalso; lia | intros LEc y11 y12 ].
        eapply ZJ.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
        change (Z.of_N (16 + Z.to_N 112)) with 128.
        (* malloc(128), through the heap interface *)
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_liftP_bind RNG (amallocD RESV 128) _ d s
                  (fun (r : option aptrA) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
                     match r with
                     | Some p => psa_so s' = psa_so s
                         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.amalloc_post CI AHEAPa L RNG
                              (wz rmal) (wz S1) x3 (wz RATP_A) x8 (wz S1) wv x19 x20 x21 (wz SHB) x23 x24 x25
                              (wz vA) x27 FR fc (psa_m s) LB 128 lo m (psa_m s', Some p) RNG' ms'
                     | None => False
                     end)).
        { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_amalloc.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.implF_epost_mono.
          - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ (psa_m s) LB 128 lo tr RESV);
              rewrite ?unsigned_lit by lia;
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX.
            all: first [ exact HA | exact MI | exact ST | exact RV | exact LOA | exact UNW | exact S0NE | exact SP16
                       | exact RMP | reflexivity
                       | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia])
                       | lia ].
          - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd]. split; [reflexivity| exact PO]. }
        (* after malloc: the new block A of 128 bytes *)
        intros r s' RNG' ms' HQ1. destruct r as [p|]; [|contradiction].
        destruct HQ1 as (SOE & LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                         & EMS & MI2 & ST2 & HPR & RR).
        subst ms'. cbn [snd fst] in RR. destruct RR as (A & junk2 & EA & BR & HA2 & BLK & RA & RAS & _). subst a0'.
        cbv beta iota.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_modify_ret.
        change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in MI2, ST2, BLK.
        rewrite unsigned_lit in HPR, ST2 by lia.
        assert (MAL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA AI L RNG RNG' S1 112 lo s s' LB m m2 p A).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA.
          split; [exact LE|]. split; [exact SOE|]. split; [exact MI2|]. split; [exact ST2|].
          split; [exact HPR|]. split; [exact BR|]. split; [exact HA2|]. split; [exists junk2; exact BLK|].
          split; [exact RA| exact RAS]. }
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_malA_ok AI L RNG RNG' S1 vA 112 lo v d s s' LB m
                    m2 p A PRE MAL) as (AR & MP).
        eapply (ZM FR fc S1 vA _ RNG' m2 A); [lia | intros E; exfalso; lia | intros _].
        (* __asan_memset(A, 0, 128): mmap-port's footprint contract *)
        destruct MP as (MP1 & MP2 & MP3 & MP4 & MP5 & MP6 & MP7 & MP8 & MP9 & MP10 & MP11 & MP12 & MP13 & MP14 & MP15 & MP16
                        & MP17).
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
        { eapply (MSETF RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m2 A 0 128);
            rewrite ?unsigned_lit by lia;
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
          all: first [ assumption | reflexivity | (intros _; split; assumption) | (intros _; assumption) | lia ]. }
        intros ms' POST.
        destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS3 & FL & AG & SZ3 & GR
                          & MI3).
        subst ms'.
        change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SZ3, MI3.
        rewrite unsigned_lit in AG, SZ3 by lia.
        assert (MSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA S1 A (16 + 112) m2 m3).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA.
          split; [exact FL|]. split; [exact AG|]. split; [exact SZ3|]. split; [exact GR| exact MI3]. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_msetA_ok AI L RNG RNG' S1 vA 112 lo v d s s' LB
                      m m2 m3 p A PRE MAL MSET) as LP.
        destruct LP as (V3 & MI3' & ST3 & SZV3 & BZ & SAZ & A0 & A16 & ALOB & BV & SB1 & SB2 & SH0 & SHLO & RA3 & RSA3 & RV3
                        & RVS3 & FRK).
        pose proof (vat_arena_liveA m3 vA v V3) as (CVA3 & CVL3).
        (* the block's two header words, its two shadow bytes *)
        pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 A [C8 (wz 0)] _) BZ)
          as [BZ0 BZr].
        change (Z.of_nat (cells_size [C8 (wz 0)])) with 8 in BZr.
        pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 (A + 8) [C8 (wz 0)] _)
                      BZr) as [BZ8 _].
        pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_app _ m3 (Z.shiftr A 3 + SHB)
                             [Z_to_bv 8 0] [Z_to_bv 8 0]) SAZ) as [SA0 SA1].
        change (Z.of_nat (length [Z_to_bv 8 0])) with 1 in SA1.
        assert (ESH : Z.shiftr (A + 8) 3 = Z.shiftr A 3 + 1).
        { replace (A + 8) with (A + 8 * 1) by lia. apply shr3_add; [clear - A16; Z.div_mod_to_equations; lia| lia| lia]. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le _ _ _ _ LE FSTK) as FSTK2.
        assert (R496 : rng RNG' (S1 + 496) 8)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]).
        assert (C496' : rw_cells psegs m3 (S1 + 496) [C8 (wz (vA + 176))])
          by (apply (FRK _ _ C496); [lia| change (Z.of_nat (cells_size [C8 (wz (vA + 176))])) with 8; lia]).
        assert (AMR : amem_rng A 128).
        { pose proof BR as (BK & _ & _ & _).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
          unfold amem_rng, SHB, HIGHMEM_LO. destruct BK as [[B1 B2]|[B1 B2]]; [left| right]; lia. }
        eapply (ZL FR fc S1 vA _ RNG' m3 A (mv_live v) (wz (mv_arena v)) (wz 0) (wz 0) wv);
          [ exact AMR | lia | exact S0 | lia | lia | lia | exact MI3'
          | exact SA0
          | rewrite ESH; replace (Z.shiftr A 3 + 1 + SHB) with (Z.shiftr A 3 + SHB + 1) by lia; exact SA1
          | exact C496' | exact CVA3 | exact CVL3 | exact BZ0 | exact BZ8
          | unfold VSIZE in BV; lia
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]
          | rewrite ESH; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| lia| lia]
          | exact R496
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RV3| unfold VSIZE; lia| unfold VSIZE; lia]
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA3| lia| lia]
          | ].
        intros m' MU WM MI' HC0 HC8 HCV0 HCV8.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        assert (LINK : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA vA 112 v A m3 m').
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA.
          split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split.
          - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' A
                            [C8 (wz (mv_arena v))] [C8 (wz (16 + 112))])).
            split; [exact HC0| change (Z.of_nat (cells_size [C8 (wz (mv_arena v))])) with 8; exact HC8].
          - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m' (vA + 176)
                            [C8 (wz A)] [C8 (wz (mv_live v + (16 + 112)))])).
            split; [exact HCV0|]. change (Z.of_nat (cells_size [C8 (wz A)])) with 8.
            replace (vA + 176 + 8) with (vA + 184) by lia. exact HCV8. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_linkA_ok AI L RNG RNG' S1 vA 112 lo v d s s' LB
                      m m2 m3 m' p A PRE MAL MSET LINK LOK2) as RAW.
        unfold copyz_postA. cbv beta iota.
        split; [exact LE|].
        do 16 eexists. split; [reflexivity|]. split; [exact RAW| reflexivity].
    Qed.
  End Site.
End CopyZA.
