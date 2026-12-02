(* reloc14 46989ed2276b0b18ff2e789b1a860435 *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table, the prologue's first segment again (pc-inflate's It6a_P.it_seg0,
   +0x0 .. the __asan_stack_malloc_2 call), on explicit premises (r3's record is not fixed yet), with what the return
   path needs besides: the save area at usp - 224 (ra, s0 .. s11), s1, gp and slot 88. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require CellBridge Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA RTlsA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a FrameA ShadowE1 ShadowSym RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import Rod6a Callee6ia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItCtxa.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*      (           ): TEXT-LOCAL fast path for symexF's access goals, through E1/SymEx2F's documented hook
   symexF_acc_hook0 (redefined with ::=, #[local]: importers keep the engine's own fail). For an access at address a it
   tries only the rng facts whose base occurs in a and whose form (shadow or not) matches a's, and runs each arithmetic side
   goal first over an EMPTY context (the address terms are linear in the block base and constants), then over the whole
   context. When it fails, symexF_acc's own search runs as before, so every access the engine closed is still closed.
   (         , helper under               this block word for word from            's            ) *)
Local Ltac accq_clear := let X := fresh "accq" in pose proof I as X; clear - X.
Local Ltac accq_lia := first [ solve [ accq_clear; lia ] | lia ].
Local Ltac accq_dlia := first [ solve [ accq_clear; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ].
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        match goal with
        | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
            let b := lazymatch P with ?v + _ => v | ?v => v end in
            lazymatch X with context [b] => idtac end;
            eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n); [exact H | reflexivity | accq_lia | accq_dlia]
        end
    | _ =>
        match goal with
        | H : rng RNG ?lo ?len |- _ =>
            lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
            let b := lazymatch lo with ?v + _ => v | ?v => v end in
            lazymatch a with context [b] => idtac end;
            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | accq_lia | accq_lia]
        end
    end
  end.
(*     (2) /      (           , proof only): fast paths for whole-context lia / mlia side goals. is_arithZ / keep_arith
   after            's                 (keep only the Z-arithmetic Prop facts); kq_clear empties the context;
   keep_arith_nodiv also drops the facts with a division or modulo (Z.to_euclidean_division_equations generalizes every
   one of them). Each use keeps the original tactic as its LAST alternative, so every goal it closed is still closed.
   (           this block word for word from            's              ; used in mlia, slotk and agree_k) *)
Local Ltac kq_clear := let X := fresh "kq" in pose proof I as X; clear - X.
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac keep_arith_nodiv :=
  keep_arith;
  repeat match goal with
         | H : context [Z.div _ _] |- _ => clear H
         | H : context [Z.modulo _ _] |- _ => clear H
         end.
Local Ltac slia := first [ solve [ keep_arith; lia ] | lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

(** the save area at usp - 224: the caller's ra, s0 .. s11 *)
Definition SAVEDi (regs0 : bvmap 5 word) : list (Z * nat * Z) :=
  let u := fun k : reg => bv_unsigned (getr regs0 k) in
  [(216, 8%nat, u 1%bv); (208, 8%nat, u 8%bv); (200, 8%nat, u 9%bv); (192, 8%nat, u 18%bv); (184, 8%nat, u 19%bv);
   (176, 8%nat, u 20%bv); (168, 8%nat, u 21%bv); (160, 8%nat, u 22%bv); (152, 8%nat, u 23%bv); (144, 8%nat, u 24%bv);
   (136, 8%nat, u 25%bv); (128, 8%nat, u 26%bv); (120, 8%nat, u 27%bv)].

(* a store's own cell, its address and value up to the forms symex leaves *)
Lemma cell_write_same_eq : forall mem a a' (w : nat) v v',
  a' = a -> v' mod 2 ^ (8 * Z.of_nat w) = v mod 2 ^ (8 * Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6a_segs (wbytes mem (zw a') (Z_to_le_bytes w v')) a w v.
Proof.
  intros mem a a' w v v' -> Hv Ha Haw. eapply cell_mod; [apply cell_write_same; lia | symmetry; exact Hv].
Qed.

Definition itCa0' : cfg := CFG [] [] [EVar 1%nat] [A_STKMALLOC 2] [].

Section Seg0.
Context {M : word -> option byte} {R : bvmap 5 word} {ty : codetype} {S lo codes pb usp : Z}.
Hypothesis H10 : getr R 10 = zw (Callee6i.cty6 ty).
Hypothesis H11 : getr R 11 = zw (S + 168 + 2 * lo).
Hypothesis H12 : getr R 12 = zw codes.
Hypothesis H13 : getr R 13 = zw (S + 160).
Hypothesis H14 : getr R 14 = zw pb.
Hypothesis H15 : getr R 15 = zw (S + 808).
Hypothesis H2 : getr R 2 = zw usp.
Hypothesis Hpb : pb = S + 136 \/ pb = S + 140.
Hypothesis HS : 0 < S /\ S + 7176 < 2 ^ 63.
Hypothesis Hlo : 0 <= lo /\ lo + codes <= 320 /\ 0 <= codes <= 288.
Hypothesis Husp : ATOP + 4096 + ITSTK_a <= usp.
Hypothesis Hu16 : usp mod 16 = 0.
Hypothesis Hm : mapped M (usp - ITSTK_a) ITSTK_a.
Hypothesis Ham : amem_rng (usp - ITSTK_a) ITSTK_a.
Hypothesis HRT : rt_cellsA M.
Context {RNG : footprint}.
Hypothesis FpI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Hypothesis FpU : rng RNG (usp - ITSTK_a) ITSTK_a.

(*     (         ): mlia first over an empty / division-free / arithmetic-only context, the original last (the form of
              's O2      ) *)
Local Ltac mlia := first [ solve [ kq_clear; Z.to_euclidean_division_equations; lia ]
                         | solve [ keep_arith_nodiv; Z.to_euclidean_division_equations; lia ]
                         | solve [ keep_arith; Z.to_euclidean_division_equations; lia ]
                         | (Z.to_euclidean_division_equations; lia) ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac slot :=
  repeat (first [ apply cell_write_same_eq; [lia | first [reflexivity | f_equal; lia] | lia | cbn; lia]
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia] ]).

Lemma it_seg0a :
  exists R1 m1, mstepsF s6a_segs RNG (mkst R ((waddr! AddrA.f_inflate_table) : word) M s6a_rom)
                                (mkst R1 (zw (A_STKMALLOC 2)) m1 s6a_rom)
    /\ getr R1 1 = zw IT_SMRET /\ getr R1 2 = zw (it_s1 usp) /\ getr R1 8 = zw usp /\ getr R1 10 = zw 160
    /\ getr R1 20 = zw SHB /\ getr R1 19 = zw pb /\ getr R1 21 = zw (S + 808) /\ getr R1 22 = zw (S + 168 + 2 * lo)
    /\ getr R1 24 = zw (Callee6i.cty6 ty) /\ getr R1 25 = zw codes /\ getr R1 4 = getr R 4
    /\ getr R1 9 = zw (it_s1 usp) /\ getr R1 3 = getr R 3
    /\ agree_out [(usp - ITSTK_a, ITSTK_a)] M m1 /\ (forall x, M x <> None -> m1 x <> None)
    /\ fcells s6a_segs (usp - 224) m1 (SAVEDi R) /\ cell s6a_segs m1 (it_s1 usp + 88) 8 (S + 160).
Proof.
  pose proof Hm as Hm'. unfold mapped in Hm'.
  destruct HRT as (Hshb & Huar & HUG & _ & _).
  pose proof (shbase_cells s6a_segs M Hshb) as (Hgot & Hvar).
  pose proof (CellBridge.rw_cells_C8_cell s6a_segs M _ _ HUG) as Hug.
  pose proof (CellBridge.rw_cells_C4_cell s6a_segs M _ _ Huar) as Hflag.
  pose proof (ATOP_range) as HAT.
  assert (Hty : 0 <= Callee6i.cty6 ty < 3) by (destruct ty; cbn; lia).
  pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
  unfold ATOP_MIN, ATOP_MAX, ITSTK_a, ITFR_a, Callee6a.AM_STK in *.
  assert (Hs1 : Z.land (usp + -224) (-32) = usp - 224 \/ Z.land (usp + -224) (-32) = usp - 240).
  { pose proof (it_s1_range usp Hu16 ltac:(unfold ITFR_a; lia)) as [E _]. unfold it_s1, ITFR_a in E.
    replace (usp + -224) with (usp - 224) by lia. exact E. }
  unfold cell in Hgot, Hvar, Hug, Hflag.
  change (rdn s6a_segs M (zw A_SHGOT) 8 = Some (Z_to_le_bytes 8 A_SHVAR))
    with (rdn s6a_segs M (zw (0 + AddrA.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrA.d___asan_shadow_memory_dynamic_address)) in Hgot.
  change (rdn s6a_segs M (zw A_SHVAR) 8 = Some (Z_to_le_bytes 8 SHB))
    with (rdn s6a_segs M (zw (0 + AddrA.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) in Hvar.
  change (rdn s6a_segs M (zw A_UARGOT) 8 = Some (Z_to_le_bytes 8 (bv_unsigned (Z_to_bv 64 A_UAR))))
    with (rdn s6a_segs M (zw (0 + AddrA.a___asan_stack_malloc_0_2)) 8 = Some (Z_to_le_bytes 8 AddrA.d___asan_option_detect_stack_use_after_return)) in Hug.
  change (rdn s6a_segs M (zw A_UAR) 4 = Some (Z_to_le_bytes 4 (bv_unsigned (Z_to_bv 64 1))))
    with (rdn s6a_segs M (zw (0 + AddrA.d___asan_option_detect_stack_use_after_return)) 4 = Some (Z_to_le_bytes 4 1)) in Hflag.
  symF_open s6a_segs itCa0' 200%nat [false]
    [RVal (ELit AddrA.d___asan_option_detect_stack_use_after_return); RVal (ELit AddrA.d___asan_shadow_memory_dynamic_address); RVal (ELit 1); RVal (ELit 2147450880)]
    [(10, EVar 32%nat); (11, EVar 33%nat); (12, EVar 34%nat); (13, EVar 35%nat); (14, EVar 36%nat); (15, EVar 37%nat);
     (2, EVar 38%nat)]
    [(32%nat, 3); (33%nat, 2^63); (34%nat, 289); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63)]
    NoRegions [Callee6i.cty6 ty; S + 168 + 2 * lo; codes; S + 160; pb; S + 808; usp] NoVals F0 F0' RNG
    (mkst R ((waddr! AddrA.f_inflate_table) : word) M s6a_rom) R1 HR Hfr Hms.
  6: symF_ob_acc.
  (* sok: 18 conjuncts,       sum 1.22 s, max 0.16 s; ranges from the last *)
  5: symF_cut_sok.
  6-22: symF_go.
  5: symF_go.
  4: symF_ob_fb.
  3: symF_ob_vb.
  2: symF_ob_pins.
  1: symF_ob_sc.
  all: try symex_read_auto.
  all: try (left; destruct Hs1 as [Hs1|Hs1]; rewrite ?Hs1; mlia).
  all: try (destruct Hs1 as [Hs1|Hs1]; rewrite ?Hs1; mlia).
  all: try side.
  all: try mlia.
  exists R1. eexists.
  assert (Epc : zw (A_STKMALLOC 2) = ((waddr! AddrA.f___asan_stack_malloc_2) : word)) by (apply bv_eq; vm_compute; reflexivity).
  split; [rewrite Epc; exact Hms|].
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (2%bv : reg) as A2. symex_reg HR (8%bv : reg) as A8.
  symex_reg HR (10%bv : reg) as A10. symex_reg HR (20%bv : reg) as A20. symex_reg HR (19%bv : reg) as A19.
  symex_reg HR (21%bv : reg) as A21. symex_reg HR (22%bv : reg) as A22. symex_reg HR (24%bv : reg) as A24.
  symex_reg HR (25%bv : reg) as A25. symex_reg HR (9%bv : reg) as A9.
  split; [rewrite A1; reflexivity|].
  split; [rewrite A2; unfold it_s1, ITFR_a; f_equal; f_equal; lia|].
  split; [exact A8|]. split; [exact A10|]. split; [rewrite A20; reflexivity|].
  split; [exact A19|]. split; [exact A21|]. split; [exact A22|]. split; [exact A24|]. split; [exact A25|].
  split; [apply Hfr; reflexivity|].
  split; [rewrite A9; unfold it_s1, ITFR_a; f_equal; f_equal; lia|].
  split; [apply Hfr; reflexivity|].
  replace (it_s1 usp) with (Z.land (usp + -224) (-32)) by (unfold it_s1, ITFR_a; f_equal; lia).
  set (s1v := Z.land (usp + -224) (-32)) in *.
  split.
  { repeat (apply agree_out_wbytes;
            [| lia
             | rewrite ?length_Z_to_le_bytes; cbn; lia
             | intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]).
    apply agree_out_refl. }
  split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
  split.
  { unfold SAVEDi. cbv beta.
    (*     (         ): the 13 saved slots one sentence each (was: repeat (apply fcells_cons; [slot |]). in 9.3 s) *)
    apply fcells_cons; [slot |]. apply fcells_cons; [slot |]. apply fcells_cons; [slot |].
    apply fcells_cons; [slot |]. apply fcells_cons; [slot |]. apply fcells_cons; [slot |].
    apply fcells_cons; [slot |]. apply fcells_cons; [slot |]. apply fcells_cons; [slot |].
    apply fcells_cons; [slot |]. apply fcells_cons; [slot |]. apply fcells_cons; [slot |].
    apply fcells_cons; [slot |].
    apply fcells_nil. }
  slot.
Qed.
End Seg0.

(** one-byte cells and shz0 *)
Lemma mrd_cell1_0 : forall m a, cell s6a_segs m a 1 0 -> Mem.mrd s6a_segs m (Mem.wa a) = Some (Z_to_bv 8 0).
Proof.
  intros m a H. unfold cell in H. change (Z_to_le_bytes 1 0) with [Z_to_bv 8 0] in H.
  rewrite Mem.rdn_unfold in H. cbv beta iota in H. change (Mem.wa a) with (zw a).
  destruct (Mem.mrd s6a_segs m (zw a)) as [b|]; [|discriminate].
  rewrite Mem.rdn_unfold in H. cbv beta iota in H. injection H as Hb. rewrite Hb. reflexivity.
Qed.

Lemma shz0_32 : forall m P, 0 <= P -> P mod 8 = 0 -> P + 32 <= 2 ^ 60 ->
  (forall i, 0 <= i < 4 -> cell s6a_segs m (P / 2 ^ 3 + 2147450880 + i) 1 0) -> shz0 s6a_segs m P 32.
Proof.
  intros m P H0 H8 H1 C. unfold shz0, Arr.u8ro, Mem.bytes_at.
  assert (EN : nshz P 32 = 4%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia. }
  assert (ES : shadow_of P = P / 2 ^ 3 + 2147450880) by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite EN, ES. assert (0 <= P / 2 ^ 3 <= 2 ^ 57) by (change (2 ^ 3) with 8; Z.to_euclidean_division_equations; lia).
  split; [lia|]. split; [cbn [length repeat]; lia|].
  intros i Hi. cbn [length repeat] in Hi.
  destruct i as [|[|[|[|i]]]]; [| | | | lia]; cbn [nth_error repeat]; apply mrd_cell1_0; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
    first [ rewrite Z.add_0_r; replace (P / 2 ^ 3 + 2147450880) with (P / 2 ^ 3 + 2147450880 + 0) by lia; apply C; lia
          | apply C; lia ].
Qed.

(** +0x84 -> __asan_memset: the frame F' chosen (the fake frame F, or the real-stack fallback s1 - 160 when F = 0),
    its slot 112(s1), its header, its shadow (f1 / 00 / f2 / 00 / f3), and the memset call's arguments (count, 0, 32) *)
Definition itCsu : cfg := CFG [] [] [] [Callee6a.A6A_ASAN_MEMSET] [].
Definition su_clob : list reg := [1; 2; 10; 11; 12; 18; 23; 26; 27]%bv.
Lemma Epc : zw Callee6a.A6A_ASAN_MEMSET = ((waddr! AddrA.f___asan_memset) : word).
Proof. apply bv_eq; vm_compute; reflexivity. Qed.

Section Setup.
Context {s1 : Z}.
Hypothesis Hs1 : ATOP + 4096 <= s1 - 4096 /\ s1 + 224 <= 2 ^ 47 /\ s1 mod 32 = 0.
Context {RNG : footprint}.

(*     (         ): mlia first over an empty / division-free / arithmetic-only context, the original last (the form of
              's O2      ) *)
Local Ltac mlia := first [ solve [ kq_clear; Z.to_euclidean_division_equations; lia ]
                         | solve [ keep_arith_nodiv; Z.to_euclidean_division_equations; lia ]
                         | solve [ keep_arith; Z.to_euclidean_division_equations; lia ]
                         | (Z.to_euclidean_division_equations; lia) ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac slotm :=
  repeat (first [ apply cell_write_same_eq; [mlia | first [reflexivity | f_equal; mlia] | mlia | cbn; mlia]
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; mlia | cbn; mlia | mlia | cbn; mlia | cbn; mlia] ]).
Local Ltac agree_tac :=
  repeat (apply agree_out_wbytes;
          [| mlia
           | rewrite ?length_Z_to_le_bytes; cbn; mlia
           | intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; mlia ]);
  apply agree_out_refl.
(* the same with plain lia, once the frame's shadow base F / 2^3 is a named atom D (perf) *)
Local Ltac slotl :=
  repeat (first [ apply cell_write_same_eq; [lia | first [reflexivity | f_equal; lia] | lia | cbn; lia]
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia] ]).
Local Ltac agree_l :=
  repeat (apply agree_out_wbytes;
          [| lia
           | rewrite ?length_Z_to_le_bytes; cbn; lia
           | intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply agree_out_refl.
(*     (         ): slotl / agree_l first over the Z-arithmetic facts only (keep_arith), the originals as fallback *)
Local Ltac slotk := first [solve [keep_arith; slotl] | slotl].
Local Ltac agree_k := first [solve [keep_arith; agree_l] | agree_l].

(* the fake path: F <> 0 from __asan_stack_malloc_2 *)
Lemma blk_SUf : forall regs m F,
  getr regs 2 = zw s1 -> getr regs 9 = zw s1 -> getr regs 10 = zw F -> getr regs 20 = zw SHB ->
  0 < F -> F mod 64 = 0 -> F + 256 <= ATOP ->
  (forall x : word, F <= bv_unsigned x < F + 24 -> m x <> None) ->
  (forall x : word, F / 2 ^ 3 + 2147450880 <= bv_unsigned x < F / 2 ^ 3 + 2147450880 + 20 -> m x <> None) ->
  (forall x : word, s1 + 112 <= bv_unsigned x < s1 + 120 -> m x <> None) ->
  rng RNG s1 224 -> rng RNG F 24 -> rng RNG (F / 2 ^ 3 + 2147450880) 20 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs (zw IT_SMRET) m s6a_rom) (mkst R (zw Callee6a.A6A_ASAN_MEMSET) m' s6a_rom)
    /\ getr R 1 = zw IT_MSRET /\ getr R 2 = zw s1 /\ getr R 10 = zw (F + 32) /\ getr R 11 = zw 0 /\ getr R 12 = zw 32
    /\ getr R 18 = zw F /\ getr R 23 = zw (F + 32) /\ getr R 26 = zw (F / 2 ^ 3 + 2147450880) /\ getr R 27 = zw F
    /\ (forall r, reg_in r su_clob = false -> getr R r = getr regs r)
    /\ agree_out [(s1 + 112, 8); (F, 24); (F / 2 ^ 3 + 2147450880, 20)] m m' /\ (forall x, m x <> None -> m' x <> None)
    /\ cell s6a_segs m' (s1 + 112) 8 F /\ shz0 s6a_segs m' (F + 32) 32 /\ shz0 s6a_segs m' (F + 96) 32.
Proof.
  intros regs m F H2 H9 H10 H20 HF0 HF64 HF1 HmF HmSh HmS Fps1 FpF FpFs.
  pose proof ATOP_range as HAT. unfold ATOP_MIN, ATOP_MAX in HAT.
  assert (HD : 0 <= F / 2 ^ 3 <= 2 ^ 44) by (change (2 ^ 3) with 8; mlia).
  symF_open s6a_segs itCsu 80%nat [true] (@nil (option expr))
    [(2, EVar 32%nat); (9, EVar 32%nat); (10, EVar 33%nat); (20, ELit 2147450880)]
    [(32%nat, 2^63); (33%nat, 2^63)] NoRegions [s1; F] NoVals F0 F0' RNG
    (mkst regs (zw IT_SMRET) m s6a_rom) R HR Hfr Hms.
  (* acc: 24 conjuncts,       sum 2.11 s, max 0.15 s; ranges from the last *)
  6: symF_cut_acc.
  20-29: symF_go.
  6-19: symF_go.
  (* sok: 27 conjuncts,       sum 1.76 s, max 0.08 s; ranges from the last *)
  5: symF_cut_sok.
  15-31: symF_go.
  5-14: symF_go.
  4: symF_ob_fb.
  3: symF_ob_vb.
  2: symF_ob_pins.
  1: symF_ob_sc.
  all: try side.
  all: try mlia.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "SUF-LEFT" G end.
  exists R; eexists; split; [rewrite Epc; exact Hms|].
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (2%bv : reg) as A2. symex_reg HR (10%bv : reg) as A10.
  symex_reg HR (11%bv : reg) as A11. symex_reg HR (12%bv : reg) as A12. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (23%bv : reg) as A23. symex_reg HR (26%bv : reg) as A26. symex_reg HR (27%bv : reg) as A27.
  split; [rewrite A1; reflexivity|]. split; [exact A2|]. split; [rewrite A10; reflexivity|].
  split; [exact A11|]. split; [exact A12|]. split; [exact A18|]. split; [rewrite A23; reflexivity|].
  split; [rewrite A26; f_equal; mlia|]. split; [exact A27|].
  split; [intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity|].
  assert (HD8 : 8 * (F / 2 ^ 3) = F) by (change (2 ^ 3) with 8; mlia).
  assert (E32 : (F + 32) / 2 ^ 3 = F / 2 ^ 3 + 4 /\ (F + 96) / 2 ^ 3 = F / 2 ^ 3 + 12)
    by (change (2 ^ 3) with 8; split; mlia).
  set (D := F / 2 ^ 3) in *. clearbody D.
  split; [agree_k|].
  split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
  split; [slotk|].
  (*     (         ): the two shz0 goals, their side goals and their four shadow bytes one sentence each (was one
     sentence: 7.6 s in blk_SUf, 13.0 s in blk_SUr) *)
  split.
  - apply shz0_32. 1: mlia. 1: mlia. 1: mlia.
    intros i Hi; rewrite ?(proj1 E32), ?(proj2 E32).
    assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
    destruct Ei as [Ei|[Ei|[Ei|Ei] ] ]; subst i.
    4: slotk. 3: slotk. 2: slotk. 1: slotk.
  - apply shz0_32. 1: mlia. 1: mlia. 1: mlia.
    intros i Hi; rewrite ?(proj1 E32), ?(proj2 E32).
    assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
    destruct Ei as [Ei|[Ei|[Ei|Ei] ] ]; subst i.
    4: slotk. 3: slotk. 2: slotk. 1: slotk.
Qed.

Lemma land_m32_s : forall x, Z.land x (-32) = x / 32 * 32.
Proof.
  intros x. change (-32) with (Z.lnot 31). rewrite <- Z.ldiff_land. change 31 with (Z.ones 5).
  rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 5) with 32. lia.
Qed.

(* the real-stack path: F = 0, the frame at (s1 - 160) & -32 = s1 - 160 after a one-trip page       at s1 - 4096 *)
Lemma blk_SUr : forall regs m,
  getr regs 2 = zw s1 -> getr regs 9 = zw s1 -> getr regs 10 = zw 0 -> getr regs 20 = zw SHB ->
  (forall x : word, s1 - 4096 <= bv_unsigned x < s1 - 4088 -> m x <> None) ->
  (forall x : word, s1 - 160 <= bv_unsigned x < s1 - 136 -> m x <> None) ->
  (forall x : word, (s1 - 160) / 2 ^ 3 + 2147450880 <= bv_unsigned x < (s1 - 160) / 2 ^ 3 + 2147450880 + 20 -> m x <> None) ->
  (forall x : word, s1 + 112 <= bv_unsigned x < s1 + 120 -> m x <> None) ->
  rng RNG (s1 - 4096) 4320 -> rng RNG ((s1 - 160) / 2 ^ 3 + 2147450880) 20 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs (zw IT_SMRET) m s6a_rom) (mkst R (zw Callee6a.A6A_ASAN_MEMSET) m' s6a_rom)
    /\ getr R 1 = zw IT_MSRET /\ getr R 2 = zw (s1 - 160) /\ getr R 10 = zw (s1 - 160 + 32) /\ getr R 11 = zw 0
    /\ getr R 12 = zw 32 /\ getr R 18 = zw 0 /\ getr R 23 = zw (s1 - 160 + 32)
    /\ getr R 26 = zw ((s1 - 160) / 2 ^ 3 + 2147450880) /\ getr R 27 = zw (s1 - 160)
    /\ (forall r, reg_in r su_clob = false -> getr R r = getr regs r)
    /\ agree_out [(s1 - 4096, 8); (s1 + 112, 8); (s1 - 160, 24); ((s1 - 160) / 2 ^ 3 + 2147450880, 20)] m m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ cell s6a_segs m' (s1 + 112) 8 (s1 - 160) /\ shz0 s6a_segs m' (s1 - 160 + 32) 32
    /\ shz0 s6a_segs m' (s1 - 160 + 96) 32.
Proof.
  intros regs m H2 H9 H10 H20 HmP HmF HmSh HmS FpP FpFs.
  pose proof ATOP_range as HAT. unfold ATOP_MIN, ATOP_MAX in HAT.
  assert (E1 : Z.land (s1 + -160) (-32) = s1 - 160) by (rewrite land_m32_s; mlia).
  assert (E2 : Z.land (s1 + -160) 18446744073709551584 = s1 - 160)
    by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.land_m32 by lia; mlia).
  assert (HD : 0 <= (s1 - 160) / 2 ^ 3 <= 2 ^ 44) by (change (2 ^ 3) with 8; mlia).
  symF_open s6a_segs itCsu 80%nat [false; false] (@nil (option expr))
    [(2, EVar 32%nat); (9, EVar 32%nat); (10, ELit 0); (20, ELit 2147450880)]
    [(32%nat, 2^63)] NoRegions [s1] NoVals F0 F0' RNG
    (mkst regs (zw IT_SMRET) m s6a_rom) R HR Hfr Hms.
  (* acc: 25 conjuncts,       sum 3.89 s, max 0.19 s; ranges from the last *)
  6: symF_cut_acc.
  25-30: symF_go.
  19-24: symF_go.
  13-18: symF_go.
  6-12: symF_go.
  (* sok: 28 conjuncts,       sum 2.65 s, max 0.12 s; ranges from the last *)
  5: symF_cut_sok.
  22-32: symF_go.
  11-21: symF_go.
  5-10: symF_go.
  4: symF_ob_fb.
  3: symF_ob_vb.
  2: symF_ob_pins.
  1: symF_ob_sc.
  all: rewrite ?E1, ?E2.
  all: rewrite ?(Z.mod_small (s1 - 160) (2 ^ 64)) by lia.
  all: try symex_sok_auto.
  all: try side.
  all: try mlia.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "SUR-LEFT" G end.
  exists R; eexists; split; [rewrite Epc; exact Hms|].
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (2%bv : reg) as A2. symex_reg HR (10%bv : reg) as A10.
  symex_reg HR (11%bv : reg) as A11. symex_reg HR (12%bv : reg) as A12. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (23%bv : reg) as A23. symex_reg HR (26%bv : reg) as A26. symex_reg HR (27%bv : reg) as A27.
  rewrite ?E1, ?E2 in A2, A10, A23, A26, A27.
  split; [rewrite A1; reflexivity|]. split; [rewrite A2; f_equal; mlia|]. split; [rewrite A10; f_equal; mlia|].
  split; [exact A11|]. split; [exact A12|]. split; [exact A18|]. split; [rewrite A23; f_equal; mlia|].
  split; [rewrite A26; f_equal; mlia|]. split; [rewrite A27; f_equal; mlia|].
  split; [intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity|].
  rewrite ?E1, ?E2. rewrite ?(Z.mod_small (s1 - 160) (2 ^ 64)) by lia.
  assert (HD8 : 8 * ((s1 - 160) / 2 ^ 3) = s1 - 160) by (change (2 ^ 3) with 8; mlia).
  assert (E32 : (s1 - 160 + 32) / 2 ^ 3 = (s1 - 160) / 2 ^ 3 + 4 /\ (s1 - 160 + 96) / 2 ^ 3 = (s1 - 160) / 2 ^ 3 + 12)
    by (change (2 ^ 3) with 8; split; mlia).
  set (D := (s1 - 160) / 2 ^ 3) in *. clearbody D.
  split; [agree_k|].
  split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
  split; [slotk|].
  (*     (         ): the two shz0 goals, their side goals and their four shadow bytes one sentence each (was one
     sentence: 7.6 s in blk_SUf, 13.0 s in blk_SUr) *)
  split.
  - apply shz0_32. 1: mlia. 1: mlia. 1: mlia.
    intros i Hi; rewrite ?(proj1 E32), ?(proj2 E32).
    assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
    destruct Ei as [Ei|[Ei|[Ei|Ei] ] ]; subst i.
    4: slotk. 3: slotk. 2: slotk. 1: slotk.
  - apply shz0_32. 1: mlia. 1: mlia. 1: mlia.
    intros i Hi; rewrite ?(proj1 E32), ?(proj2 E32).
    assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
    destruct Ei as [Ei|[Ei|[Ei|Ei] ] ]; subst i.
    4: slotk. 3: slotk. 2: slotk. 1: slotk.
Qed.
End Setup.
End FXG.
