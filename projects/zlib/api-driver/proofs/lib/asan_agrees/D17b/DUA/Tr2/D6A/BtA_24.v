(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 20f3dfdfbf5d684c0e80e3f6091b6958 *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 24: the blocks around the stack_malloc call:
   the head (entry .. the call, +0x70) with its saved registers and its registers (BtHead6a's run, now with a post),
   and the frame selection after the call (+0x74 .. +0xac): the fake frame when stack_malloc gave one, else the real
   frame 96 bytes below the aligned sp, after the       store at sa - 4096. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_20.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Head.
Variables (mem : word -> option byte) (S D : Z) (ra : word) (sp : Z) (RNG : footprint).

Hypothesis HRT : rt_cellsA mem.
Hypothesis HSP : HIGHMEM_LO + 288 <= sp <= 2 ^ 47.
Hypothesis HMF : mapped mem (sp - 288) 288.
Hypothesis HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Hypothesis HRF : rng RNG (sp - 288) 288.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF
      | _ => acc_by HRI
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | sh_rd
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc ].

Definition bhC : cfg := CFG [] [] [EVar 1%nat] [(addr! AddrA.f___asan_stack_malloc_1)] [].
(* EVar 32 S, 33 D, 34 sp, 35 .. 47 the registers the head saves (x1, x8, x9, x18 .. x27) *)
Definition bhVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63);
   (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64);
   (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64);
   (47%nat, 2 ^ 64)].
Definition bhP : list (Z * expr) :=
  [(10, EVar 32); (11, EVar 33); (2, EVar 34); (1, EVar 35); (8, EVar 36); (9, EVar 37); (18, EVar 38);
   (19, EVar 39); (20, EVar 40); (21, EVar 41); (22, EVar 42); (23, EVar 43); (24, EVar 44); (25, EVar 45);
   (26, EVar 46); (27, EVar 47)].

Local Ltac run fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in bhVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs bhC fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* the registers the head sets *)
Definition HDCLOB : list reg := [1; 2; 8; 9; 10; 11; 12; 18; 19; 26]%bv.

Lemma hd_A : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw D -> getr regs 1 = ra -> getr regs 2 = zw sp ->
  0 <= S < 2 ^ 63 -> 0 <= D < 2 ^ 63 ->
  exists R m1,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_build_tree) : word) mem s6a_rom)
            (mkst R ((waddr! AddrA.f___asan_stack_malloc_1) : word) m1 s6a_rom)
    /\ BtA_20.SAV sp m1 regs
    /\ agree_out [(sp - 288, 288)] mem m1
    /\ getr R 1 = zw (addr! (AddrA.f_build_tree + 0x74)) /\ getr R 2 = zw (Z.land (sp - 288) (-32))
    /\ getr R 8 = zw sp /\ getr R 9 = zw (Z.land (sp - 288) (-32)) /\ getr R 18 = zw D /\ getr R 19 = zw S
    /\ getr R 26 = zw 2147450880 /\ getr R 10 = zw 96
    /\ (forall r : reg, reg_in r HDCLOB = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P1 P2 HS HD.
  destruct HRT as (HSB & HUO & HUG & _ & _).
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  pose proof (uar_on_cell s6a_segs mem HUO) as G3. unfold cell, A_UAR in G3.
  pose proof (CellBridge.rw_cells_C8_cell _ _ _ _ HUG) as G4.
  change (Z_to_bv 64 A_UAR) with (zw A_UAR) in G4. rewrite u_zw_small in G4 by (unfold A_UAR; lia).
  unfold cell, A_UARGOT, A_UAR in G4.
  (*                (r2 relabel): the four runtime cells by their r2 names (ShadowA's A_SHGOT / A_SHVAR, StackA's A_UAR,
     RtCellsA's A_UARGOT), written with the AddrA names those definitions stand for, so the read facts carry numerals *)
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrA.a___asan_memcpy_2)) 8
                = Some (Z_to_le_bytes 8 AddrA.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrA.d___asan_shadow_memory_dynamic_address)) 8
                = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  (* the UAR flag and its GOT cell: RtCellsA's A_UAR / A_UARGOT *)
  assert (G3' : rdn s6a_segs mem (zw (0 + AddrA.d___asan_option_detect_stack_use_after_return)) 4
                = Some (Z_to_le_bytes 4 1)) by exact G3.
  assert (G4' : rdn s6a_segs mem (zw (0 + AddrA.a___asan_stack_malloc_0_2)) 8
                = Some (Z_to_le_bytes 8 AddrA.d___asan_option_detect_stack_use_after_return)) by exact G4.
  pose proof HMF as MF. unfold mapped in MF. unfold HIGHMEM_LO in HSP.
  pose proof (u64_range (getr regs 1)). pose proof (u64_range (getr regs 8)). pose proof (u64_range (getr regs 9)).
  pose proof (u64_range (getr regs 18)). pose proof (u64_range (getr regs 19)). pose proof (u64_range (getr regs 20)).
  pose proof (u64_range (getr regs 21)). pose proof (u64_range (getr regs 22)). pose proof (u64_range (getr regs 23)).
  pose proof (u64_range (getr regs 24)). pose proof (u64_range (getr regs 25)). pose proof (u64_range (getr regs 26)).
  pose proof (u64_range (getr regs 27)).
  run 40%nat [false]
      [RVal (ELit AddrA.d___asan_option_detect_stack_use_after_return); RVal (ELit AddrA.d___asan_shadow_memory_dynamic_address); RVal (ELit 1);
       RVal (ELit 2147450880)]
      bhP [S; D; sp; bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9);
           bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20);
           bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23);
           bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26);
           bv_unsigned (getr regs 27)] NoVals.
  all: try (eexists; split; [eassumption | rewrite bytes_le_to_Z_le; reflexivity]).
  all: try symex_read_auto.
  all: try (match goal with H : mstepsF _ _ _ _ |- _ => fail 1 | |- getr _ _ = zw (bv_unsigned _) => symmetry; apply zw_u end).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M; split; [exact Hms|]; clear Hms
  end.
  split.
  { unfold BtA_20.SAV. repeat split.
    all: repeat (first [ apply BtA_1.cell_write_same_eqmA;
                         [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                       | apply cell_write_other;
                         [ | lia | cbn; lia | lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]). }
  split.
  { repeat (apply agree_out_wbytes;
            [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
              | rewrite ?length_Z_to_le_bytes; apply sub_franges_here; cbn; lia ]).
    apply agree_out_refl. }
  repeat split.
  all: try (let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A end).
  all: first [ reflexivity
             | replace (sp + -288) with (sp - 288) by lia; reflexivity
             | let r := fresh "r" in let Hr := fresh "Hr" in
               intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity ].
Qed.

End Head.

(* ---------------- the frame selection after stack_malloc, +0x74 .. +0xac ---------------- *)
Section Sel.
Variables (m : word -> option byte) (sa : Z) (RNG : footprint).

Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw ?E, _) =>
      match goal with H : rng RNG _ _ |- _ => eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc ].

Definition bsC : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_build_tree + 0xac))] [].
(* EVar 32 the fake frame, 33 sa *)
Definition bsVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63)].

Local Ltac run fuel dirs pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in bsVB in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs bsC fuel dirs NoReads pinsv vbv NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* stack_malloc gave a fake frame F: the frame is F, and Fv = F *)
Lemma sel_fakeA : forall regs F,
  getr regs 10 = zw F -> 0 < F < 2 ^ 63 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x74)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0xac)) : word) m s6a_rom)
    /\ getr R 15 = zw F /\ getr R 25 = zw F
    /\ (forall r : reg, reg_in r [15; 25]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs F P10 HF.
  run 10%nat [true] [(10, EVar 32)] [F; 0].
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ _ _) => exists R; split; [exact Hms|]; clear Hms
  end.
  repeat split.
  all: try (let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A end).
  all: first [ reflexivity
             | let r := fresh "r" in let Hr := fresh "Hr" in
               intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity ].
Qed.

(* no fake frame: the real frame 96 bytes below sa, after the       of the 4 KiB under sa *)
Lemma sel_realA : forall regs,
  getr regs 10 = zw 0 -> getr regs 2 = zw sa -> sa mod 32 = 0 -> 4096 <= sa < 2 ^ 63 ->
  mapped m (sa - 4096) 8 -> rng RNG (sa - 4096) 8 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x74)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0xac)) : word) m' s6a_rom)
    /\ agree_out [(sa - 4096, 8)] m m'
    /\ getr R 15 = zw 0 /\ getr R 25 = zw (sa - 96) /\ getr R 2 = zw (sa - 96)
    /\ (forall r : reg, reg_in r [2; 10; 15; 25]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P2 Hsa Hsa1 MP RP.
  pose proof MP as MP'. unfold mapped in MP'.
  assert (EL : Z.land (sa + -96) (-32) = sa - 96) by (rewrite land_m32; Z.div_mod_to_equations; lia).
  run 20%nat [false; false] [(10, ELit 0); (2, EVar 33)] [0; sa].
  all: try (match goal with H : mstepsF _ _ _ _ |- _ => fail 1 | |- _ => rewrite EL, !szwrap_small by lia; lia end).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M; split; [exact Hms|]; clear Hms
  end.
  split.
  { repeat (apply agree_out_wbytes;
            [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
              | rewrite ?length_Z_to_le_bytes; apply sub_franges_here; cbn; lia ]).
    apply agree_out_refl. }
  repeat split.
  all: try (let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A end).
  all: first [ reflexivity
             | rewrite EL; reflexivity
             | let r := fresh "r" in let Hr := fresh "Hr" in
               intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity ].
Qed.

End Sel.
End FXG.
