(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its
   Requires); Proof using lines that clear unused section variables on 78 section lemmas. Addresses of these builds
   written as names of their symbol modules, Symbols.Asan and Symbols.AsanUbsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: node_droprange and mmap_null call versions of kn_havoc and kn_grant_filter that
   compute the facts' table once (kn_havocM and the new kn_grant_filterM, proved equal in kn_grant_filterM_eq). *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanPlanCore.v, SHA-256
   213b35329481491e9c06cc02bece5c850b6c078b456ad32dcb6a91c72559003a; the items that hold data of
   asan_agrees_alloc_forced_only/AS/AsanPlanCore.v; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: one definition that nothing uses left out; loads and names of other files brought
   up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanPlanCore_data.v, SHA-256
   684cadc4d3cd6bd99ecf928e368a7cc53c28b04a00c6f980051c756310db8255; with the module paths of this target. *)
(* 2 modules: data of the program that stood in AsanPlanCore (APC, APC_2). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Logic.FunctionalExtensionality.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AxSymExec3And3More
  AxSymExec3B AsanPlanCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module APC.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Logic.FunctionalExtensionality LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel AxSymExec3And3More.AxSymExec3.AX2 AxSymExec3B.AX2B.
#[local] Hint Rewrite AsanPlanCore.APC.kentry_apart_bB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kentry_apart_bpB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kn_unfillB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.havoc1B_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.havoc1pB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kn_havocB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kwr_cutB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.cutout1B_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.cutout1pB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kn_cutoutB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kreadZB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kread8eB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kwritableB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kwritable_xB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kzero_xB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kfill_xB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.off_image_xB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.flat_xB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.len_eqbB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.page_alignedB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.xlo1B_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.xhi1B_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.xb2B_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.xlo2B_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.xhi2B_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kread_bytesB_eqf' AsanPlanCore.APC.kread_bytesB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.find_containingB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.shadow_ofB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.end_hi2B_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.shadow_band_okB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.shadow_factsB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.inside_mapsB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.in_bandB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.safe_rangeB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.grant_keep_bB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kn_grant_filterB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.pd_okB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.kn_rezeroB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.amap_matchB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.copy_factsB_eqf' AsanPlanCore.APC.copy_factsB_eqf : bceq.
#[local] Hint Rewrite AsanPlanCore.APC.img_covB_eqf : bceq.
Definition SEALED_W : Z := 0x3e64656c6165733c.
Definition MAXVA_LEN : Z := 180.
Definition MAXVA_POST : list (nat * Z) :=
  [(10%nat, 0x7fffffffffff); (11%nat, 0xffffffffffffffff); (12%nat, 0x3333333333333333);
   (13%nat, 0x0f0f0f0f0f0f0f0f); (14%nat, 0x0101010101010101); (15%nat, 0x7fffc00000000000)].
Section WithSegs.
Variable A : AsanPlanCore.APC.atable.
Local Abbreviation off_image_x := (AsanPlanCore.APC.off_image_x A).
Local Abbreviation off_image_xB := (AsanPlanCore.APC.off_image_xB A).
Local Abbreviation off_image_xB_eqf := (AsanPlanCore.APC.off_image_xB_eqf A).
Variable nx0 : nat.
Local Abbreviation fresh_ok := (AsanPlanCore.APC.fresh_ok nx0).
Local Abbreviation after_call := (AsanPlanCore.APC.after_call nx0).
Definition summary_istrncpy_ref (cs : AsanPlanCore.APC.acs) : option AsanPlanCore.APC.acs :=
  let k := AsanPlanCore.APC.kn cs in
  if negb (Z.eqb (AsanPlanCore.APC.pc cs) (AsanPlanCore.APC.x_istrncpy A)) then None else
  match AsanPlanCore.APC.ret_lit cs, AsanPlanCore.APC.reg_lit cs 11, AsanPlanCore.APC.reg_lit cs 12 with
  | Some ret, Some src, Some n =>
      if negb (Z.eqb src (AsanPlanCore.APC.x_sealed A) && Z.eqb n 4095)%bool then None else
      let dst := AsanPlanCore.APC.reg cs 10 in
      let '(db, dk) := split_lit dst in
      match xhi k dst with
      | Some dhi =>
          match (if off_image_x k db dk (ELit 4095) then Some k
                 else match dst with ELit d => Some (AsanPlanCore.APC.kimg_cut k (d mod two64) 4095) | _ => None end)
                   with
          | None => None
          | Some k0 =>
              if (Z.ltb (dhi + 4095) two64 && Z.leb 0 (AsanPlanCore.APC.x_sealed A) && Z.ltb (AsanPlanCore.APC.x_sealed
                A + 9) two64
                  && AsanPlanCore.APC.kwritable_x k k db dk (ELit 4095) && AsanPlanCore.APC.img_cov k0
                    (AsanPlanCore.APC.x_sealed A) (AsanPlanCore.APC.x_sealed A + 9)
                  && ranges_apart_x k db dk (ELit 4095) (ELit 0) (AsanPlanCore.APC.x_sealed A) (ELit 9))%bool then
                after_call cs ret (Some dst)
                  (KWord (SA db dk) 8 (ELit SEALED_W) :: KZero (SA db (dk + 8)) (ELit 4087) :: AsanPlanCore.APC.kn_havoc
                    k0 db dk (ELit 4095))
              else None
          end
      | None => None
      end
  | _, _, _ => None
  end.
Definition summary_istrncpy (cs : AsanPlanCore.APC.acs) : option AsanPlanCore.APC.acs :=
  let k := AsanPlanCore.APC.kn cs in let bc := mkbc k in
  if negb (Z.eqb (AsanPlanCore.APC.pc cs) (AsanPlanCore.APC.x_istrncpy A)) then None else
  match AsanPlanCore.APC.ret_lit cs, AsanPlanCore.APC.reg_lit cs 11, AsanPlanCore.APC.reg_lit cs 12 with
  | Some ret, Some src, Some n =>
      if negb (Z.eqb src (AsanPlanCore.APC.x_sealed A) && Z.eqb n 4095)%bool then None else
      let dst := AsanPlanCore.APC.reg cs 10 in
      let '(db, dk) := split_lit dst in
      match xhiB bc dst with
      | Some dhi =>
          match (if off_image_xB bc db dk (ELit 4095) then Some k
                 else match dst with ELit d => Some (AsanPlanCore.APC.kimg_cut k (d mod two64) 4095) | _ => None end)
                   with
          | None => None
          | Some k0 =>
              if (Z.ltb (dhi + 4095) two64 && Z.leb 0 (AsanPlanCore.APC.x_sealed A) && Z.ltb (AsanPlanCore.APC.x_sealed
                A + 9) two64
                  && AsanPlanCore.APC.kwritable_xB bc k db dk (ELit 4095) && AsanPlanCore.APC.img_cov k0
                    (AsanPlanCore.APC.x_sealed A) (AsanPlanCore.APC.x_sealed A + 9)
                  && ranges_apart_xB bc db dk (ELit 4095) (ELit 0) (AsanPlanCore.APC.x_sealed A) (ELit 9))%bool then
                after_call cs ret (Some dst)
                  (KWord (SA db dk) 8 (ELit SEALED_W) :: KZero (SA db (dk + 8)) (ELit 4087) ::
                    AsanPlanCore.APC.kn_havocM k0 db dk (ELit 4095))
              else None
          end
      | None => None
      end
  | _, _, _ => None
  end.
Lemma summary_istrncpy_eq : forall cs, summary_istrncpy cs = summary_istrncpy_ref cs.
Proof using A nx0. ltac2:(PinC.pin_clear [@A; @nx0]). intros. unfold summary_istrncpy, summary_istrncpy_ref. unfold
  AsanPlanCore.APC.ehi,
  AsanPlanCore.APC.elo. rewrite ?AsanPlanCore.APC.kwritable_xB_eqf, ?off_image_xB_eqf, ?ranges_apart_xB_eqf, ?xhiB_eqf,
    ?AsanPlanCore.APC.kn_havocM_eq. reflexivity. Qed.
Definition summary_popfree (cs : AsanPlanCore.APC.acs) (args : list expr) : option AsanPlanCore.APC.acs :=
  let k := AsanPlanCore.APC.kn cs in
  if negb (Z.eqb (AsanPlanCore.APC.pc cs) (AsanPlanCore.APC.x_popfree A)) then None else
  match args, AsanPlanCore.APC.reg_lit cs 10, AsanPlanCore.APC.reg_lit cs 12, AsanPlanCore.APC.reg_lit cs 21,
    AsanPlanCore.APC.reg_lit cs 19 with
  | [ELit K], Some i, Some c, Some s, Some n =>
      let e := AsanPlanCore.APC.reg cs 11 in
      let cnt := n - i in
      let lo := AsanPlanCore.APC.eaddz e (- (4 * n)) in
      let '(lb, lk) := split_lit lo in
      match xlo k e, xhi k e with
      | Some el, Some eh =>
          if (Z.leb 0 i && Z.ltb i n && Z.leb (4 * n) el && Z.ltb eh two64 && Z.leb 0 c && Z.leb 0 s
              && Z.ltb (c + cnt * s) two64 && Z.leb 0 K && Z.leb K cnt && Z.ltb (AsanPlanCore.APC.pc cs + 32) two64
              && fresh_ok cs && AsanPlanCore.APC.kwritable_x k k lb lk (ELit (4 * cnt)) && off_image_x k lb lk (ELit (4
                * cnt)))%bool then
            let k1 := AsanPlanCore.APC.kn_havoc k lb lk (ELit (4 * cnt)) in
            let kunk := if Z.ltb K cnt then [KUnk (SA lb lk) (ELit (4 * (cnt - K)))] else [] in
            let sr := s_regs (AsanPlanCore.APC.a_ss cs) in
            let sr' := sr_upd (sr_upd (sr_upd (sr_upd sr 10 (ELit n)) 12 (ELit (c + cnt * s)))
                                      14 (ELit ((c + (cnt - 1) * s) / 16))) 15 lo in
            Some (AsanPlanCore.APC.with_ss cs (AsanPlanCore.APC.mk_ss (AsanPlanCore.APC.pc cs + 32) sr'
              (AsanPlanCore.APC.popfree_facts lb lk cnt c s (Z.to_nat K) ++ kunk ++ k1) (AsanPlanCore.APC.nxt cs)))
          else None
      | _, _ => None
      end
  | _, _, _, _, _ => None
  end.
Definition summary_maxva (cs : AsanPlanCore.APC.acs) : option AsanPlanCore.APC.acs :=
  if (Z.eqb (AsanPlanCore.APC.x_maxva A) 0 || negb (Z.eqb (AsanPlanCore.APC.pc cs) (AsanPlanCore.APC.x_maxva A)))%bool
    then None else
  let k := AsanPlanCore.APC.kn cs in
  match xlo k (AsanPlanCore.APC.reg cs 10), xhi k (AsanPlanCore.APC.reg cs 10) with
  | Some lo, Some hi =>
      if (Z.leb AsanPlanCore.APC.TWO46 lo && Z.ltb hi AsanPlanCore.APC.TWO47)%bool
      then Some (AsanPlanCore.APC.set_pc (fold_left (fun c rv => AsanPlanCore.APC.set_reg c (fst rv) (ELit (snd rv)))
        MAXVA_POST cs) (AsanPlanCore.APC.pc cs + MAXVA_LEN))
      else None
  | _, _ => None
  end.
End WithSegs.
End APC.

Module APC_2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Logic.FunctionalExtensionality LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import AxSymExec3And3More.AxSymExec3.AX2.
Definition init_kn_with (r : Z) (atr : kentry) (A : AsanPlanCore.APC.atable) : list kentry :=
  [KRange (EVar AsanPlanCore.APC.V_S1) 0xFFFF0000 0xFFFFFFFF; KRange (EVar AsanPlanCore.APC.V_S2) 0 255; KRange (EVar
    AsanPlanCore.APC.V_SP) 0 7;
   KRange (AsanPlanCore.APC.eaddz (AsanPlanCore.APC.e_atrandom r) 16) 0x7fff800000c0 0x800000000000; KRange
     AsanPlanCore.APC.e_atr8 0xFFFF0000001 (0xFFFFFFFFFC5 - 4 * r);
   KRange AsanPlanCore.APC.e_sp0 0x7fff80000000 0x7fffffffff40; KRange AsanPlanCore.APC.e_pd 0x7fff80000000
     0x7ffffffff000;
   KRange (AsanPlanCore.APC.eadd (AsanPlanCore.APC.escale 4096 (EVar AsanPlanCore.APC.V_S1)) (AsanPlanCore.APC.eadd
     (AsanPlanCore.APC.escale 2 (EVar AsanPlanCore.APC.V_S2)) (AsanPlanCore.APC.escale 512 (EVar
     AsanPlanCore.APC.V_SP)))) 0xFFFF0000000 0xFFFFFFFFFE8;
   KRange (EVar AsanPlanCore.APC.V_ARGC) 1 1024; KRange (EVar AsanPlanCore.APC.V_ENVC) 0 256; KRange (EVar
     AsanPlanCore.APC.V_L0) 0 131071; KRange (EVar AsanPlanCore.APC.V_L1) 0 131071;
   KRange (EVar AsanPlanCore.APC.V_UID) 0 0xFFFFFFFE; KRange (EVar AsanPlanCore.APC.V_HW) 0 0x3FFFFF; KRange (EVar
     AsanPlanCore.APC.V_G) 0 1;
   KRange (EVar AsanPlanCore.APC.V_W) 0 4110; KRange (EVar AsanPlanCore.APC.V_BRK) (AsanPlanCore.APC.img_hi A / 4096)
     ((AsanPlanCore.APC.img_hi A + AsanPlanCore.APC.BRK_ASLR) / 4096);
   KWr (SA AsanPlanCore.APC.e_sp0 (-6144513)) (ELit 6144513); KZero (SA AsanPlanCore.APC.e_sp0 (-6144513)) (ELit
     6144513);
   KWord (SA AsanPlanCore.APC.e_sp0 0) 8 (EVar AsanPlanCore.APC.V_ARGC); KWord (SA AsanPlanCore.APC.e_sp0 8) 8
     (AsanPlanCore.APC.e_str0 r); AsanPlanCore.APC.kw_argv1 (AsanPlanCore.APC.e_argv1w r)]
  ++ AsanPlanCore.APC.auxw 10 16 (EVar AsanPlanCore.APC.V_HW) ++ AsanPlanCore.APC.auxw 13 3 (ELit
    (AsanPlanCore.APC.ph_addr_z A)) ++ AsanPlanCore.APC.auxw 14 4 (ELit (AsanPlanCore.APC.ph_ent_z A)) ++
    AsanPlanCore.APC.auxw 15 5 (ELit (AsanPlanCore.APC.ph_num_z A)) ++ AsanPlanCore.APC.auxw 11 6 (ELit 4096)
  ++ AsanPlanCore.APC.auxw 19 11 (EVar AsanPlanCore.APC.V_UID) ++ AsanPlanCore.APC.auxw 20 12 (EVar
    AsanPlanCore.APC.V_UID) ++ AsanPlanCore.APC.auxw 23 23 (ELit 0) ++ AsanPlanCore.APC.auxw 24 25
    (AsanPlanCore.APC.e_atrandom r)
  ++ AsanPlanCore.APC.auxw (26 + 2 * r) 0 (ELit 0)
  ++ [atr;
      KImg (AsanPlanCore.APC.img_lo A) (AsanPlanCore.APC.img_hi A); KWr (SA (ELit 0) (AsanPlanCore.APC.rw_lo A)) (ELit
        (AsanPlanCore.APC.rw_len A))]
  (* the rest of the 27 / 29-pair auxv, appended last so earlier fact positions stay *)
  ++ AsanPlanCore.APC.auxv_more r A.
Definition init_kn (r : Z) (A : AsanPlanCore.APC.atable) : list kentry := init_kn_with r (AsanPlanCore.APC.atr_entry r)
  A.
Definition init_kn_zero (r : Z) (A : AsanPlanCore.APC.atable) : list kentry := init_kn_with r
  (AsanPlanCore.APC.atr_entry_zero r) A.
Definition init_acs_of (r : Z) (A : AsanPlanCore.APC.atable) : AsanPlanCore.APC.acs := AsanPlanCore.APC.init_acs_of_with
  (init_kn r A) A.
Definition init_acs_of_zero (r : Z) (A : AsanPlanCore.APC.atable) : AsanPlanCore.APC.acs :=
  AsanPlanCore.APC.init_acs_of_with (init_kn_zero r A) A.
End APC_2.
