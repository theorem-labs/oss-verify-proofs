(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*     (          P1,               ): the 11-15 decimal address literals named in          's ASan r2 forms (AddrAU names;
   addr! = Lib.AddrEval, the value as a literal): image range img_lo / img_hi, A_SHGOT / A_SHVAR, img_hi / 8, the order table
   d_inflateBack__order; values (u16 bounds, loop bounds, FAKESZ / 8) are kept. *)
(* BOTH (unit-d           ,             's layer; NEW both text, template ZIBA/IbEntA1.v         's successor in the     
   tree): inflateBack's prologue on the dsl BOTH image (                                          e786d02d, L122538 ..
   L122570, + 0x0 .. + 0x7c): the 608-byte save area (`add sp,sp,-608`; 0(sp - 608) = 0; 13 saves at 600 .. 504, ib_saved),
   s0 = sp, s1 = (sp - 608) & -32 = FA, then `sd a4,352(s1) ; sd a3,360(s1) ; sd a2,456(s1) ; sd a1,448(s1)` (out_desc,
   out, in_desc, in to the frame), a2 / a1 = the use-after-return flag's and the shadow base's .got slots (d33e8 / d3390),
   a2 = the flag (1: StackA.uar_on), s7 = SHB, s2 = strm (`mv s2,a0`), `beqz a2` not taken, a0 = 64, and the call to
   __asan_stack_malloc_0 (ra = + 0x80) with sp = FA. Against the ASan text the registers that change are: s7 (x23) holds
   SHB (ASan s9), s2 (x18) holds strm (ASan s6), and out / out_desc / in / in_desc go to frame cells (ASan: s2 / s4 / s10
   and FA + 432). *)
(*            (ZIB_A, the entry, part 1,           ): inflateBack's prologue on the dsl ASan image (g-residue's
                   , +0x0 .. +0x7c), the ASan twin of               's first stretch: the 576-byte save area with its
   13 saves (0(sp - 576) = 0), s0 = sp, s1 = (sp - 576) realigned to 32 (FA), in() to FA + 432, s2 = out, s3 = out_desc,
   s9 = in_desc, s4 = strm, s8 = the shadow base (through its .got slot), the use-after-return flag read through its
   .got slot (1: StackA.uar_on), a0 = 64, and the call to __asan_stack_malloc_0 with sp = FA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(** __asan_stack_malloc_0's entry and the return point after the call *)
Definition pcb_sm0 : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_stack_malloc_0.
Definition pcb_ret0 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x80)).
Definition ibP_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [pcb_sm0] [].

Lemma ib_pro_a : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (sp : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi + 1024 <= sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR 4 1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB ->
  (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of sp <= bv_unsigned x < sp -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of sp) (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of sp) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_ib) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcb_sm0) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcb_ret0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of sp) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of sp)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 64 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
    (* BOTH: `mv s2,a0` (strm) at + 0x70; out / out_desc / in / in_desc go to the frame at + 0x48 .. + 0x54 *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 2; 8; 9; 10; 11; 12; 18; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
    /\ (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R (Z_to_bv 5 r))))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of sp + 352) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of sp + 360) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of sp + 448) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of sp + 456) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12))
    /\ (forall x : word, ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of sp <= bv_unsigned x < sp) -> M' x = M x)
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R sp H2 Hsp Hsp16 CUG CU CSG CSV WF Rf Rimg.
  pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
  assert (Fl : Z.land (sp + -608) (-32) = fa_of sp) by (unfold fa_of, IB_SAVE; f_equal; lia).
  (* the four runtime cells' addresses as literals (computed from their AddrA names, so any image set works) *)
  let ugt := eval vm_compute in RtCellsA.A_UARGOT in
  let uar := eval vm_compute in StackA.A_UAR in
  let shg := eval vm_compute in A_SHGOT in
  let shv := eval vm_compute in A_SHVAR in
  let uar4 := eval vm_compute in (StackA.A_UAR + 4) in
  assert (Ei : uar4 < AddrAU.img_hi) by (vm_compute; reflexivity);
  assert (E1 : RtCellsA.A_UARGOT = ugt) by reflexivity; assert (E2 : StackA.A_UAR = uar) by reflexivity;
  assert (E3 : A_SHGOT = shg) by reflexivity; assert (E4 : A_SHVAR = shv) by reflexivity;
  rewrite E1, E2 in CUG; rewrite E2 in CU; rewrite E3, E4 in CSG; rewrite E4 in CSV; unfold SHB in CSV;
  unfold IB_SAVE in *;
  unfold pcb_ib, pcb_sm0; symex_pc_lit;
  symexF s6a_segs ibP_C 40%nat [false]
    [RVal (ELit uar); RVal (ELit shv); RVal (ELit 1); RVal (ELit 2147450880)]
    [(2, EVar 32%nat)]
    [(32%nat, 2 ^ 48)]
    NoRegions [sp] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0))) M s6a_rom) R' HR Hfr Hms.
  all: try rewrite Fl.
  all: try side.
  all: try (eapply rng_acc_litZ; [exact Rf | reflexivity | lia | lia]).
  all: try (first [eapply ib_cell_read8 | eapply ib_cell_read4]; [eassumption | lia | reflexivity]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PRO" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  rewrite !Fl.
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; exact Fl|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (9%bv : reg) as A; rewrite A; f_equal; exact Fl|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity|].
  split.
  { intros r o Hin. cbn in Hin.
    repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|]); contradiction. }
  split; [cthru|].
  split; [cthru|].
  split; [cthru|].
  split; [cthru|].
  split.
  { intros x Hx. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
