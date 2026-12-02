(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/BtA_24.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/BtA_24.v md5                                  (five-pattern guard OK):                                      +
                  , then                +                 (                  ). Dis compare (                  ): build_tree
   (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the      AddrAU.
   Hand edits after the port: none. Symbol plus offset only. *)
(*                                 (           , symbol plus offset only, comments too): 4 comment spot(s) holding absolute addresses in the inherited comments renamed BY HAND to the AddrAU names the code uses (                   ); code unchanged. *)
(*                                    (                   rule;                      ): the 11-15 decimal values retarget_r5 leaves, by AddrAU names in the placed ASan twin's spellings: 1 x the 11-15 image range; 1 x the 11-15 .got slot of __asan_shadow_memory_dynamic_address (AU .got+0x60,           ); 3 x the 11-15 address of that variable; 1 x the 11-15 .got slot of __asan_option_detect_stack_use_after_return (AU .got+0xb8,           ); 2 x the 11-15 address of that variable. The u16 bounds `< 65536` stay. *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* seat G (           , subagent of           ), the both image: build_tree, part 24, the blocks around the stack_malloc call, RE-WALKED on the both code (both-patched.dis l.131441-      ), made by                         from the ASan text D6A/BtA_24.v and g/both/edits/BtA_24.b1.edits; the runs' dirs are the branch rows of the filed path tool                      (g/both/ev/P5-bta24-*.tsv). What the both code changes: the frame is 480 bytes (ASan 288); the head's first store is a zero at the new sp (l.131442); the head SPILLS the state's address to the frame cell sa + 280 (l.131466: the ASan code keeps it in s3) and holds the shadow base in s11 (ASan s10); behind the call the frame's address goes to a4 (ASan a5 and s9) and a0 keeps what stack_malloc gave; the selection ends at f + 0xa8 (ASan f + 0xac), where part 1's pro2 starts. The runtime cells' addresses are the both image's (the shadow base's GOT slot and variable, the flag and its GOT slot (AU names: the GOT slot AddrAU.a___asan_memcpy_2 = .got+0x60 holding AddrAU.d___asan_shadow_memory_dynamic_address; the flag AddrAU.d___asan_option_detect_stack_use_after_return and its GOT slot AddrAU.a___asan_stack_malloc_0_2 = .got+0xb8)). The other comments are the ASan text's. *)
(* reloc14 20f3dfdfbf5d684c0e80e3f6091b6958 *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 24: the blocks around the stack_malloc call:
   the head (entry .. the call, +0x70) with its saved registers and its registers (BtHead6a's run, now with a post),
   and the frame selection after the call (+0x74 .. +0xac): the fake frame when stack_malloc gave one, else the real
   frame 96 bytes below the aligned sp, after the       store at sa - 4096. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_20.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require SymSplitF6a.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Head.
Variables (mem : word -> option byte) (S D : Z) (ra : word) (sp : Z) (RNG : footprint).

Hypothesis HRT : rt_cellsA mem.
Hypothesis HSP : HIGHMEM_LO + 480 <= sp <= 2 ^ 47.
Hypothesis HMF : mapped mem (sp - 480) 480.
Hypothesis HRI : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Hypothesis HRF : rng RNG (sp - 480) 480.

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

Definition bhC : cfg := CFG [] [] [EVar 1%nat] [(addr! AddrAU.f___asan_stack_malloc_1)] [].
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
(* run_open: the head's run with its six side-condition asserts left open as goals 1-6; scm is the run's own closer
   match; go24 closes one cut conjunct (the engine's own tail, then scm); sav_cell finds one saved-register cell through
   the head's stores (a store apart from the cell first, the cell's own store when that fails) *)
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in bhVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    SymSplitF6a.symF_open s6a_segs bhC fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac go24 := SymSplitF6a.symF_go; scm.
Local Ltac sav_cell :=
  repeat (first [ apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ]
                | apply BtA_1.cell_write_same_eqmA;
                  [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ] ]).

(* the registers the head sets *)
Definition HDCLOB : list reg := [1; 2; 8; 9; 10; 11; 12; 18; 27]%bv.

Lemma hd_A : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw D -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  0 <= S < 2 ^ 63 -> 0 <= D < 2 ^ 63 ->
  exists R m1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_stack_malloc_1) : word) m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_20.SAV sp m1 regs
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (Z.land (sp - 480) (-32) + 280) 8 S
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(sp - 480, 480)] mem m1
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x74)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land (sp - 480) (-32))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land (sp - 480) (-32)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw D
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 96
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r HDCLOB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HMF HRF HRI HRT HSP.
  intros regs P10 P11 P1 P2 HS HD.
  destruct HRT as (HSB & HUO & HUG & _ & _).
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  pose proof (uar_on_cell s6a_segs mem HUO) as G3. unfold cell, A_UAR in G3.
  pose proof (CellBridge.rw_cells_C8_cell _ _ _ _ HUG) as G4.
  change (Z_to_bv 64 A_UAR) with (zw A_UAR) in G4. rewrite u_zw_small in G4 by (unfold A_UAR; lia).
  unfold cell, A_UARGOT, A_UAR in G4.
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  (* seat G, the both image: the UAR flag __asan_option_detect_stack_use_after_return (AU: AddrAU.d___asan_option_detect_stack_use_after_return) and its GOT cell (AU: AddrAU.a___asan_stack_malloc_0_2 = .got+0xb8, read by l.131462
     `ld a2,160(a2)`), RtCellsA's A_UAR / A_UARGOT; the shadow base's GOT cell (AU: AddrAU.a___asan_memcpy_2 = .got+0x60, l.131463) *)
  assert (G3' : rdn s6a_segs mem (zw (0 + AddrAU.d___asan_option_detect_stack_use_after_return)) 4 = Some (Z_to_le_bytes 4 1)) by exact G3.
  assert (G4' : rdn s6a_segs mem (zw (0 + AddrAU.a___asan_stack_malloc_0_2)) 8 = Some (Z_to_le_bytes 8 AddrAU.d___asan_option_detect_stack_use_after_return)) by exact G4.
  (* seat G, the both image: the frame's address sa = (sp - 480) & -32 is at most 31 below the 480-byte frame; the
     head stores through it (the spill of S at sa + 280, l.131466) *)
  assert (HLA : sp - 511 <= Z.land (sp + -480) (-32) <= sp - 480) by (rewrite land_m32; Z.div_mod_to_equations; lia).
  pose proof HMF as MF. unfold mapped in MF. unfold HIGHMEM_LO in HSP.
  pose proof (u64_range (getr regs 1)). pose proof (u64_range (getr regs 8)). pose proof (u64_range (getr regs 9)).
  pose proof (u64_range (getr regs 18)). pose proof (u64_range (getr regs 19)). pose proof (u64_range (getr regs 20)).
  pose proof (u64_range (getr regs 21)). pose proof (u64_range (getr regs 22)). pose proof (u64_range (getr regs 23)).
  pose proof (u64_range (getr regs 24)). pose proof (u64_range (getr regs 25)). pose proof (u64_range (getr regs 26)).
  pose proof (u64_range (getr regs 27)).
  run_open 40%nat [false]
      [RVal (ELit AddrAU.d___asan_option_detect_stack_use_after_return); RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 1);
       RVal (ELit 2147450880)]
      bhP [S; D; sp; bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9);
           bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20);
           bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23);
           bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26);
           bv_unsigned (getr regs 27)] NoVals.
  6: SymSplitF6a.symF_cut_acc.
  5: SymSplitF6a.symF_cut_sok.
  4: SymSplitF6a.symF_cut_fb.
  3: SymSplitF6a.symF_cut_vb.
  2: SymSplitF6a.symF_cut_pins.
  1: SymSplitF6a.symF_cut_sc.
  79-91: go24.
  70-78: go24.
  65-69: go24.
  59-64: go24.
  22-58: go24.
  16-21: go24.
  11-15: go24.
  1-10: go24.
  all: try (eexists; split; [eassumption | rewrite bytes_le_to_Z_le; reflexivity]).
  all: try symex_read_auto.
  all: try (match goal with H : mstepsF _ _ _ _ |- _ => fail 1 | |- getr _ _ = zw (bv_unsigned _) => symmetry; apply zw_u end).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) => exists R, M; split; [exact Hms|]; clear Hms
  end.
  split.
  { unfold BtA_20.SAV. repeat split.
    11-13: sav_cell.
    10: sav_cell.
    9: sav_cell.
    8: sav_cell.
    7: sav_cell.
    6: sav_cell.
    5: sav_cell.
    4: sav_cell.
    3: sav_cell.
    2: sav_cell.
    1: sav_cell. }
  split.
  { (* seat G, the both image: the spill of S, the head's last store *)
    replace (sp - 480) with (sp + -480) by lia.
    repeat (first [ apply BtA_1.cell_write_same_eqmA;
                    [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                  | apply cell_write_other;
                    [ | lia | cbn; lia | lia
                    | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                    | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]). }
  split.
  { repeat (apply agree_out_wbytes;
            [ | lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
              | rewrite ?length_Z_to_le_bytes; apply sub_franges_here;
                cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ]).
    apply agree_out_refl. }
  repeat split.
  all: try (let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A end).
  all: first [ reflexivity
             | replace (sp + -480) with (sp - 480) by lia; reflexivity
             | let r := fresh "r" in let Hr := fresh "Hr" in
               intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity ].
Qed.

End Head.

(* ---------------- the frame selection after stack_malloc, +0x74 .. +0xa8 (the both image, l.131470-      ) ---------------- *)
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

Definition bsC : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_build_tree + 0xa8))] [].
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
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F -> 0 < F < 2 ^ 63 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x74)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0xa8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using.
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
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa -> sa mod 32 = 0 -> 4096 <= sa < 2 ^ 63 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (sa - 4096) 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sa - 4096) 8 ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x74)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0xa8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(sa - 4096, 8)] m m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sa - 96) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sa - 96)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [2; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using.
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
