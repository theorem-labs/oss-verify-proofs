(*                      AU PORT (                         , helper            the U2 chain;                   ,                       ):
   D17b/DUAU/Tr2/Zc/ZcU2EntA1.v from the 11-15 Both text D17b/Both/DUA/Zc/ZcU2EntA1.v (             , unreplayed; md5                                 ) by the Both route,
                     (TOOLS         ): port_r4 +            , retarget_r5 +                       's dis compare (      ): the
   zlib functions these walks step (uncompress2_z, uncompress2, uncompress, inflateInit_, inflateEnd, updatewindow) are EQUAL
   AU r2 vs 11-15 Both up to addresses.
   CHANGES beyond the tools' paths / names / values (decided with          ,       ; statements otherwise unchanged): the 11-15 image span (its decimal spelling) -> the AU image `rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)` (1 premise); 1 closed-numeral `Ei` assert (an 11-15 bound number below AddrAU.img_hi) deleted;       the Hin repeat-destruct one sentence per c2_saved entry (13); comments: the source's absolute addresses of the zlib 1.4 ASan listing (      ) written as <function>+<offset> of that listing.
   JT1: NO U2 text walks inflate (ZcU2LoopA2's pcz_infl = AddrAU.f_inflate is only the STOP address of the uncompress2 walks;
   inflate is used through its contract), so the inflate+0x4f4 .rodata object, the one AU / Both difference, is never read.
   DATA CHECK (                   (3);          's read-only tools over the AU r2 pin's unstripped twin and the 11-15 Both
   build,       ): the data the U2 walks and statements read are equal on both: fa_n, inflate_table.lbase / lext / dbase /
   dext BYTES-EQUAL (               ); uncompress2_z's two .rodata references (+0xcc the frame description, +0x1d4 the
   version string) STR-EQUAL (            ); its / uncompress2's / uncompress's .got loads SAME-SYM (                 ).
       inputs:          's AU Zc C2 / shared texts,          's J6BA/IbRt6a 000fccf3,          's J6BA/IbStk6a c0696d5e.
   No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                    (md5         ) with the patch list                             (0 patches). A MECHANICAL twin: no patch; only the Require rules and the whole-image constants. Every statement is the template's, word for word. *)
(* reloc14 50d849432ac912cf168d4f6eeab72d31 *)
(* unit-d            (ZC on ASan, W5): uncompress2's prologue on the dsl ASan image, +0x0 .. the call of
   __asan_stack_malloc_2 (+0x78): ZcC2EntA1.c2_pro_a at uncompress2's frame. The 160-byte save area with its 13 saves
   (0(sp - 160) = 0), s0 = sp, s1 = (sp - 160) realigned to 32 (FA), s2 = sourceLen, s3 = destLen, s4 = source,
   s7 = dest, s10 = the shadow base (through its .got slot), the use-after-return flag read through its .got slot
   (1: StackA.uar_on), a0 = 192, ra = +0x7c. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(** uncompress2's entry and the return point after __asan_stack_malloc_2 *)
(* zlib 1.4 (      ,           ): the body is uncompress2_z's now (uncompress2_z+0x0; uncompress2 and uncompress are wrappers).
   Its prologue to the call of __asan_stack_malloc_2 has the 1.3.1 shape and offsets; the register roles are
   s3 = destLen, s4 = sourceLen (1.3.1: s2), s6 = source (1.3.1: s4), s7 = dest, s10 = the shadow base, and the
   scratch register for the flag is a2 (1.3.1: a3). u2_pro_a's post names the 1.4 roles; pcz_u2 keeps its name. *)
Definition pcz_u2 : Z := AddrAU.f_uncompress2_z.
Definition pcz_u2ret0 : Z := (addr! (AddrAU.f_uncompress2_z + 0x7c)).
Definition u2P_C : cfg := CFG [] [] [] [ZcC2EntA1.pcz_sm2] [].

Lemma u2_pro_a : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (sp : Z),
  getr R 2 = zw sp -> AddrAU.img_hi + 1024 <= sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  cell s6a_segs M RtCellsA.A_UARGOT 8 StackA.A_UAR -> cell s6a_segs M StackA.A_UAR 4 1 ->
  cell s6a_segs M A_SHGOT 8 A_SHVAR -> cell s6a_segs M A_SHVAR 8 SHB ->
  (forall x : word, fz_of sp <= bv_unsigned x < sp -> M x <> None) ->
  rng RNG (fz_of sp) (sp - fz_of sp) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2) M s6a_rom) (mkst R' (zw ZcC2EntA1.pcz_sm2) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2ret0 /\ getr R' 2 = zw (fz_of sp) /\ getr R' 8 = zw sp /\ getr R' 9 = zw (fz_of sp)
    /\ getr R' 10 = zw 192 /\ getr R' 26 = zw SHB
    /\ getr R' 20 = getr R 13 /\ getr R' 19 = getr R 11 /\ getr R' 22 = getr R 12 /\ getr R' 23 = getr R 10
    /\ (forall q, reg_in q [1; 2; 8; 9; 10; 11; 12; 19; 20; 22; 23; 26]%bv = false -> getr R' q = getr R q)
    /\ (forall r o, In (r, o) ZcC2EntA1.c2_saved ->
          cell s6a_segs M' (sp - ZC_SAVE + o) 8 (bv_unsigned (getr R (Z_to_bv 5 r))))
    /\ cell s6a_segs M' (sp - ZC_SAVE) 8 0
    /\ (forall x : word, ~ (fz_of sp <= bv_unsigned x < sp) -> M' x = M x)
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R sp H2 Hsp Hsp16 CUG CU CSG CSV WF Rf Rimg.
  pose proof (fz_of_bounds sp) as (Fa1 & Fa2).
  assert (Fl : Z.land (sp + -160) (-32) = fz_of sp) by (unfold fz_of, ZC_SAVE; f_equal; lia).
  assert (Fa3 : fz_of sp = sp - 160 \/ fz_of sp = sp - 176).
  { rewrite fz_of_eq. unfold ZC_SAVE.
    pose proof (Z.div_mod (sp - 160) 32 ltac:(lia)) as E. pose proof (Z.mod_pos_bound (sp - 160) 32 ltac:(lia)) as B.
    pose proof (Z.div_mod sp 16 ltac:(lia)) as E2. rewrite Hsp16 in E2. lia. }
  unfold ZC_SAVE in *.
  let g1 := eval vm_compute in RtCellsA.A_UARGOT in let u := eval vm_compute in StackA.A_UAR in
  let g2 := eval vm_compute in A_SHGOT in let v := eval vm_compute in A_SHVAR in
  change RtCellsA.A_UARGOT with g1 in CUG; change StackA.A_UAR with u in CUG, CU;
  change A_SHGOT with g2 in CSG; change A_SHVAR with v in CSG, CSV.
  unfold SHB in CSV.
  unfold pcz_u2, ZcC2EntA1.pcz_sm2. symex_pc_lit.
  let u := eval vm_compute in StackA.A_UAR in let v := eval vm_compute in A_SHVAR in
  symexF s6a_segs u2P_C 40%nat [false]
    [RVal (ELit u); RVal (ELit v); RVal (ELit 1); RVal (ELit 2147450880)]
    [(2, EVar 32%nat)]
    [(32%nat, 2 ^ 48)]
    NoRegions [sp] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_uncompress2_z + 0))) M s6a_rom) R' HR Hfr Hms.
  all: try rewrite Fl.
  all: try side.
  all: try (eapply rng_acc_litZ; [exact Rf | reflexivity | lia | lia]).
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4]; [eassumption | lia | reflexivity]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2PRO" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  rewrite ?Fl.
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; exact Fl|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (9%bv : reg) as A; rewrite A; f_equal; exact Fl|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [symex_reg HR (23%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity|].
  split.
  { intros r o Hin. cbn in Hin.
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; zc_cthru|].
    contradiction. }
  split; [zc_cthru|].
  split.
  { intros x Hx. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
