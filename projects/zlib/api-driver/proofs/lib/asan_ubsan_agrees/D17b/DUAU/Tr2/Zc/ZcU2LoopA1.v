(*                      AU PORT (                         , helper            the U2 chain;                   ,                       ):
   D17b/DUAU/Tr2/Zc/ZcU2LoopA1.v from the 11-15 Both text D17b/Both/DUA/Zc/ZcU2LoopA1.v (             , unreplayed; md5                                 ) by the Both route,
                     (TOOLS         ): port_r4 +            , retarget_r5 +                       's dis compare (      ): the
   zlib functions these walks step (uncompress2_z, uncompress2, uncompress, inflateInit_, inflateEnd, updatewindow) are EQUAL
   AU r2 vs 11-15 Both up to addresses.
   CHANGES beyond the tools' paths / names / values (decided with          ,       ; statements otherwise unchanged): 1 closed-numeral Ei assert deleted; comments: the source's absolute addresses of the zlib 1.4 ASan listing (      ) written as <function>+<offset> of that listing.
   JT1: NO U2 text walks inflate (ZcU2LoopA2's pcz_infl = AddrAU.f_inflate is only the STOP address of the uncompress2 walks;
   inflate is used through its contract), so the inflate+0x4f4 .rodata object, the one AU / Both difference, is never read.
   DATA CHECK (                   (3);          's read-only tools over the AU r2 pin's unstripped twin and the 11-15 Both
   build,       ): the data the U2 walks and statements read are equal on both: fa_n, inflate_table.lbase / lext / dbase /
   dext BYTES-EQUAL (               ); uncompress2_z's two .rodata references (+0xcc the frame description, +0x1d4 the
   version string) STR-EQUAL (            ); its / uncompress2's / uncompress's .got loads SAME-SYM (                 ).
       inputs:          's AU Zc C2 / shared texts,          's J6BA/IbRt6a 000fccf3,          's J6BA/IbStk6a c0696d5e.
   No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                     (md5         ) with the patch list                             (4 patches). RE-WALKED on the both image: the pcs + 0x1e4 / + 0x3c0 (the template: + 0x1d4 / + 0x3b0); u2_setup's premise for left names x21 (the template: x19): the both code keeps left in s5. *)
(* reloc14 00da8f7f5be18dcb9215fe7f2599139a *)
(* unit-d            (ZC on ASan, W5): uncompress2's straight-line pieces after inflateInit_ (+0x210 ..), on the dsl
   ASan image: ZcCLoopA1 at uncompress2's copy. S = the stream (s7), s4 = the output (dest or buf), s10 = the shadow
   base then max.
   - u2_fail: inflateInit_ failed (a0 <> 0): to the epilogue (+0x214);
   - u2_setup: inflateInit_ succeeded: next_out's shadow check, next_out = s4, avail_out = 0, s10 = max (0xffffffff),
     then to the out-refill (+0x33c). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcU2EpiA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* zlib 1.4 (      ,           ): uncompress2_z after inflateInit_ (+0x1d4). A failure code falls into the epilogue
   (+0x1d8) past a beqz that is not taken, as at 1.3.1. The success path is out of line at uncompress2_z+0x354 (+0x354): it reads
   dest back from the frame word FA + 24 (twice; FA = s1 and that cell are new premises), tests dest | left <> 0
   (taken under 0 < dst; s3 = left a new premise), checks the shadow byte of stream + 24, stores next_out = dest and
   avail_out = 0, and builds the cap in s6 (x22; 1.3.1: s10, which keeps the shadow base now); the out-refill is at
   +0x3b0 (uncompress2_z+0x3b0). *)
(* BOTH (b3): + 0x1e4 / + 0x3c0 (the template: + 0x1d4 / + 0x3b0); left is in s5 (x21) on both, not s3 *)
Definition pcz_u2ii_r : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_uncompress2_z + 0x1e4)).
Definition pcz_u2out : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_uncompress2_z + 0x3c0)).
(** max = 0xffffffff, as uncompress2 builds it (li a1,-1; srli s10,a1,32) *)
Definition U2MAXZ : Z := 4294967295.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition u2F_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2rel] [].
Definition u2S_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [pcz_u2out] [].

(** inflateInit_ failed: straight to the epilogue *)
Lemma u2_fail : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (rc : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rc -> 0 <= rc < 2 ^ 64 -> rc <> 0 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcz_u2ii_r) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2rel) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R rc H10 Hrc Hnz.
  unfold pcz_u2ii_r, pcz_u2rel. symex_pc_lit.
  symexF s6a_segs u2F_C 4%nat [false] (@nil (option expr))
    [(10, EVar 32%nat)] [(32%nat, 2 ^ 64)]
    NoRegions [rc] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_uncompress2_z + 0x1e4))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (rewrite bv_eqb_lit0_ne; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2FAIL" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

(** inflateInit_ succeeded: next_out's check, next_out / avail_out, s10 = max, then the out-refill *)
Lemma u2_setup : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (S out FA lf : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lf ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 < out < 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= FA -> FA + 32 <= 2 ^ 47 -> 0 <= lf < 2 ^ 63 ->
  (S + 36 <= FA + 24 \/ FA + 32 <= S + 24) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ((S + 24) / 2 ^ 3 + 2147450880) 1 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 24) 8 out ->
  (forall x : word, S + 24 <= bv_unsigned x < S + 36 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S + 24) 12 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ((S + 24) / 2 ^ 3 + 2147450880) 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FA + 24) 8 ->
  exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcz_u2ii_r) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcz_u2out) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw U2MAXZ
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 22]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 24) 8 out /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 32) 4 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(S + 24, 12)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S out FA lf H10 H23 H26 H9 H19 HS HS2 HS8 Hout HFA HFA2 Hlf DSF CSH CFA WS Rs Rsh Rfa.
  assert (Ei2 : AddrAU.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (SD : 0 <= (S + 24) / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold SHB in H26.
  unfold pcz_u2ii_r, pcz_u2out. symex_pc_lit.
  symexF s6a_segs u2S_C 20%nat [true; true; false; true] [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 33%nat)]
    [(10, ELit 0); (23, EVar 32%nat); (26, ELit 2147450880); (9, EVar 34%nat); (21, EVar 35%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47); (35%nat, 2 ^ 63)]
    NoRegions [S; out; FA; lf] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_uncompress2_z + 0x1e4))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  (* zlib 1.4: dest | left <> 0 because dest <> 0 *)
  all: try (lazymatch goal with |- Z.lor _ _ <> 0 => idtac end; intro HX; apply Z.lor_eq_0_iff in HX; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2SETUP" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  split; [lazymatch goal with |- getr _ ?k = _ =>
             symex_reg HR (k : reg) as A; rewrite A;
             first [ reflexivity | f_equal; lia | apply bv_eq; vm_compute; reflexivity
                   | match goal with |- ?G => idtac "REG-U2SETUP" k G end; fail ]
           end|].
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|].
  split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
