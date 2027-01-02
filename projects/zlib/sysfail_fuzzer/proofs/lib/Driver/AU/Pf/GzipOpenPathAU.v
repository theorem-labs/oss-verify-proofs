(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Walk.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_dsl_step + ofs))).
  Definition call_pc := pc 0x72c.

  Lemma call_path :
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    ev m (wz AddrAUS.f_dsl_cstr)
      (mkR call_pc x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz 255) x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) ->
    ev m (pc 0x720)
      (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof. intros image next. unfold call_pc in next. do 3 zstep. exact next. Qed.

  Variables (shadow : Z).
  Local Notation byte8 := (Z_to_bv 8 (-8)).
  Local Notation pair8 := ([C1 byte8; C1 byte8]).
  Lemma mode_shadow mx :
    rw_cells psegsAUS mx shadow sau_ds_shcells -> rw_cells psegsAUS mx (shadow+96) pair8.
  Proof.
    intros all. set (before := firstn 96 sau_ds_shcells).
    change (rw_cells psegsAUS mx shadow (before ++ pair8 ++ skipn 98 sau_ds_shcells)) in all.
    apply (proj1 (Malloc_ifaceP.rw_cells_app _ _ _ _ _)) in all. destruct all as [_ all].
    change (Z.of_nat (cells_size before)) with 96 in all.
    apply (proj1 (Malloc_ifaceP.rw_cells_app _ _ _ _ _)) in all. exact (proj1 all).
  Qed.

  Lemma restored m' :
    AddrAUS.img_hi <= shadow+96 -> 0 <= shadow -> shadow+98 < 2^64 ->
    rw_cells psegsAUS m (shadow+96) pair8 -> rw_cells psegsAUS m' (shadow+96) pair8 ->
    munch [(shadow+96,shadow+98)] m m' -> m' = m.
  Proof.
    intros image low high ((wf & _ & _ & bytes) & _) ((_ & _ & _ & bytes') & _) keep.
    apply functional_extensionality. intro x.
    destruct (Z_lt_ge_dec (bv_unsigned x) (shadow+96)) as [out|inside].
    { apply keep. cbn [outside]. lia. }
    destruct (Z_lt_ge_dec (bv_unsigned x) (shadow+98)) as [inside'|out].
    2: { apply keep. cbn [outside]. lia. }
    set (i := Z.to_nat (bv_unsigned x - (shadow+96))).
    assert (range : (i < 2)%nat) by (unfold i; lia).
    specialize (bytes i range). specialize (bytes' i range).
    assert (addr : wa (shadow+96+Z.of_nat i) = x).
    { apply bv_eq. rewrite wa_unsigned; unfold i; rewrite Z2Nat.id by lia; lia. }
    rewrite addr,ref_mrd_overlay in bytes,bytes' by (right;lia). congruence.
  Qed.

  Lemma skip :
    AddrAUS.img_hi <= shadow+96 -> 0 <= shadow -> shadow+98 < 2^47 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m shadow sau_ds_shcells -> rng R (shadow+96) 2 ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    ev m (pc 0x3c1c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-8)) x11 x12 x13 x14 x15 x16 x17
      x18 (wz shadow) x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) ->
    ev m call_pc (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
      x18 (wz shadow) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros image low high inv cells range code next.
    assert (original : forall mx, rw_cells psegsAUS mx (shadow+96) pair8 -> munch [(shadow+96,shadow+98)] m mx -> mx = m) by (intros; apply restored; [exact image|exact low|lia|now apply mode_shadow|assumption|assumption]). pose proof (munch_refl [(shadow+96,shadow+98)] m) as mu.
    pose proof (wmono_refl psegsAUS m) as mono.
    unfold call_pc. unfold sau_ds_shcells,SAU_DS_SHPAT in cells. cbn [map] in cells. do 3 zstep. try brF_f B. do 4 zstep.
    let poison offset := zstep;
      lazymatch goal with
      | |- evtF ?segs _ _ (MS _ _ _ _ _ (write_to_mem ?mm ?a ?bs) _) =>
        let new := fresh "new" in let ok := fresh "ok" in
        pose proof (rw_cells_write segs mm shadow _ offset _ (C1 (Z_to_bv 8 (bv_unsigned (wz (-8))))) cells eq_refl eq_refl I) as new;
        pose proof (rw_cells_store_ok segs mm shadow _ offset _ 1%nat cells eq_refl eq_refl) as ok;
        change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (wz (-8)))))) with bs in new;
        clear cells; store_done; try clear ok; cbn [cell_upd csize Nat.eqb Nat.sub] in new;
        replace (Z_to_bv 8 (bv_unsigned (wz (-8)))) with byte8 in new by (apply bv_eq;reflexivity); rename new into cells
      | _ => idtac
      end in poison 96%nat; poison 97%nat.
    zstep. lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      replace mm with m by (symmetry; apply original; [apply mode_shadow; eassumption|assumption])
    end. exact next.
  Qed.
End Walk.
