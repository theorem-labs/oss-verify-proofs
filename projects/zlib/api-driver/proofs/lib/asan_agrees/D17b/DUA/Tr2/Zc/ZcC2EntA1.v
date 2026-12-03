(* reloc14 f3de757e92daf865de33c2ce75953d0d *)
(* unit-d            (ZC on ASan, W1 block 1a;          ): compress2's prologue on the set-16 dsl ASan image, +0x0 ..
   the call of __asan_stack_malloc_2 (+0x7c): the 160-byte save area with its 13 saves (0(sp - 160) = 0), s0 = sp,
   s1 = (sp - 160) realigned to 32 (FA), source stored at FA + 24, s3 = destLen, s4 = sourceLen, s6 = dest, s7 =
   level, s8 = the shadow base (through its .got slot), the use-after-return flag read through its .got slot (1:
   StackA.uar_on), a0 = 192, ra = +0x80.           's ZIBA/IbEntA1.ib_pro_a for inflateBack, at compress2's frame;
   the .got / flag values are numerals computed from the table at build time, not typed. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcKitA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(** compress2's entry, __asan_stack_malloc_2's entry and the return point after the call *)
(* zlib 1.4 (      ,           ): the body is compress2_z's now ([a1115]; compress2 and compress are wrappers). Its
   prologue to the call of __asan_stack_malloc_2 is the 1.3.1 one, instruction for instruction, but for the register
   roles: s6 = source (1.3.1: dest), s8 = dest (1.3.1: the shadow base), s11 = the shadow base, and source is no
   longer stored at FA + 24. c2_pro_a's post names the 1.4 roles; pcz_c2 keeps its name. *)
Definition pcz_c2 : Z := AddrA.f_compress2_z.
Definition pcz_sm2 : Z := AddrA.f___asan_stack_malloc_2.
Definition pcz_c2ret0 : Z := (addr! (AddrA.f_compress2_z + 0x80)).
Definition c2P_C : cfg := CFG [] [] [] [pcz_sm2] [].
(** the prologue's saves: (register, offset from sp - 160) *)
Definition c2_saved : list (Z * Z) :=
  [(1, 152); (8, 144); (9, 136); (18, 128); (19, 120); (20, 112); (21, 104); (22, 96); (23, 88); (24, 80); (25, 72);
   (26, 64); (27, 56)].

Lemma c2_pro_a : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (sp : Z),
  getr R 2 = zw sp -> AddrA.img_hi + 1024 <= sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  cell s6a_segs M RtCellsA.A_UARGOT 8 StackA.A_UAR -> cell s6a_segs M StackA.A_UAR 4 1 ->
  cell s6a_segs M A_SHGOT 8 A_SHVAR -> cell s6a_segs M A_SHVAR 8 SHB ->
  (forall x : word, fz_of sp <= bv_unsigned x < sp -> M x <> None) ->
  rng RNG (fz_of sp) (sp - fz_of sp) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_c2) M s6a_rom) (mkst R' (zw pcz_sm2) M' s6a_rom)
    /\ getr R' 1 = zw pcz_c2ret0 /\ getr R' 2 = zw (fz_of sp) /\ getr R' 8 = zw sp /\ getr R' 9 = zw (fz_of sp)
    /\ getr R' 10 = zw 192 /\ getr R' 27 = zw SHB
    /\ getr R' 19 = getr R 11 /\ getr R' 20 = getr R 13 /\ getr R' 22 = getr R 12 /\ getr R' 23 = getr R 14
    /\ getr R' 24 = getr R 10
    /\ (forall q, reg_in q [1; 2; 8; 9; 10; 11; 12; 19; 20; 22; 23; 24; 27]%bv = false -> getr R' q = getr R q)
    /\ (forall r o, In (r, o) c2_saved -> cell s6a_segs M' (sp - ZC_SAVE + o) 8 (bv_unsigned (getr R (Z_to_bv 5 r))))
    /\ cell s6a_segs M' (sp - ZC_SAVE) 8 0
    /\ (forall x : word, ~ (fz_of sp <= bv_unsigned x < sp) -> M' x = M x)
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R sp H2 Hsp Hsp16 CUG CU CSG CSV WF Rf Rimg.
  pose proof (fz_of_bounds sp) as (Fa1 & Fa2).
  assert (Fl : Z.land (sp + -160) (-32) = fz_of sp) by (unfold fz_of, ZC_SAVE; f_equal; lia).
  (* sp is 16-aligned: FA is sp - 160 or sp - 176 (the source's slot at FA + 24 misses the zero word and the saves) *)
  assert (Fa3 : fz_of sp = sp - 160 \/ fz_of sp = sp - 176).
  { rewrite fz_of_eq. unfold ZC_SAVE.
    pose proof (Z.div_mod (sp - 160) 32 ltac:(lia)) as E. pose proof (Z.mod_pos_bound (sp - 160) 32 ltac:(lia)) as B.
    pose proof (Z.div_mod sp 16 ltac:(lia)) as E2. rewrite Hsp16 in E2. lia. }
  unfold ZC_SAVE in *.
  (* the .got cells and the flag at their set's addresses, as numerals *)
  let g1 := eval vm_compute in RtCellsA.A_UARGOT in let u := eval vm_compute in StackA.A_UAR in
  let g2 := eval vm_compute in A_SHGOT in let v := eval vm_compute in A_SHVAR in
  change RtCellsA.A_UARGOT with g1 in CUG; change StackA.A_UAR with u in CUG, CU;
  change A_SHGOT with g2 in CSG; change A_SHVAR with v in CSG, CSV.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw + 4096 < AddrA.img_hi) by (vm_compute; reflexivity).
  unfold SHB in CSV.
  unfold pcz_c2, pcz_sm2. symex_pc_lit.
  let u := eval vm_compute in StackA.A_UAR in let v := eval vm_compute in A_SHVAR in
  symexF s6a_segs c2P_C 40%nat [false]
    [RVal (ELit u); RVal (ELit v); RVal (ELit 1); RVal (ELit 2147450880)]
    [(2, EVar 32%nat)]
    [(32%nat, 2 ^ 48)]
    NoRegions [sp] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_compress2_z + 0))) M s6a_rom) R' HR Hfr Hms.
  all: try rewrite Fl.
  all: try side.
  all: try (eapply rng_acc_litZ; [exact Rf | reflexivity | lia | lia]).
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4]; [eassumption | lia | reflexivity]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2PRO" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  rewrite ?Fl.
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; exact Fl|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (9%bv : reg) as A; rewrite A; f_equal; exact Fl|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (27%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [symex_reg HR (23%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity|].
  split.
  { intros r o Hin. cbn in Hin.
    (*                c2_saved's 13 entries one sentence each (was one `repeat` sentence, 2.8 s u) *)
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|]. destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|]. destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|]. destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|]. destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|]. destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|]. destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    contradiction. }
  split; [zc_cthru|].
  split.
  { intros x Hx. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
