(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/DUA/Zc/ZcC2EntA3.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 compress2_z, compress2, compress, deflateInit_, deflateInit2_ and deflateEnd are
   EQUAL up to addresses to the 11-15 Both asan-ubsan build's (1064 / 132 / 136 / 28 / 2276 / 980 bytes, the same
   instruction counts; their 12 differing instructions are low halves of PC-relative pairs that name the same symbol +
   offset on both: the shadow .got slot, the stack-use-after-return flag's .got slot, z_errmsg's .got slot, zcalloc,
   zcfree, the frame description string and the version string (both STR-EQUAL), and one .rodata constant whose loaded
   value is equal); deflate and its block functions likewise (D6A/DeflApiF6a's header). __asan_memset is the runtime
   contract (Hypothesis AMEMSET), the stack-malloc call goes through J6BA/IbRt6a / IbStk6a (          /          ).
   CHANGES: the 11-15 bound line(s) `Ei : <11-15 number> < AddrAU.img_hi` deleted (AddrAU.img_hi is a numeral
   notation, so on AU they are closed numeral facts; no sentence names Ei). *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                    (md5 53997630) with the patch list                            (3 patches). PC numbers only: compress2_z's code from the destLen shadow read on is the ASan code 8 bytes higher (B:L93724 .. L93743): + 0x170 -> + 0x178, + 0x1a8 -> + 0x1b0, + 0x1c0 -> + 0x1c8. Every statement is the template's, word for word. The header's offsets are the template's and STALE. *)
(* reloc14 a52b1321cc3bc68b745c104025eb2719 *)
(* unit-d            (ZC on ASan, W1 blocks 1b2 / 1c;          ): compress2's entry from the destLen shadow read
   (+0x184) to __asan_memset's call (+0x1a8): the 8-byte check of *destLen (its shadow byte 0), frame 48 := NF, s5 =
   *destLen, s8 = stream = NF + 32, *destLen := 0, memset(stream + 64, 0, 24) (zalloc / zfree / opaque); then from
   memset's return (+0x1ac) to deflateInit_'s call (+0x1c0): deflateInit_(stream, level, compress.c's version string,
   112), ra = +0x1c4. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA2.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* zlib 1.4 (      ,           ): compress2_z from the destLen shadow read (+0x170) to __asan_memset's call (+0x1a4),
   and from its return (+0x1a8) to deflateInit_'s call (+0x1bc, ra = +0x1c0). Against 1.3.1: NF's parking at FA + 48
   moved up into c2_ea1; here the code stores dest at FA + 24 (sd s8,24(s1): a new written range, with s8 = dst a new
   premise), tests dest <> NULL (bnez s8, taken under 0 < dst) and reads destLen's shadow byte a second time before
   *destLen := 0 (so the shadow byte must be apart from FA + 24: a new premise). *)
Definition pcz_amset : Z := AddrAU.f___asan_memset.
Definition pcz_c2ms_ret : Z := (addr! (AddrAU.f_compress2_z + 0x1b0)).
Definition pcz_dinit_ : Z := AddrAU.f_deflateInit_.
Definition pcz_c2di_ret : Z := (addr! (AddrAU.f_compress2_z + 0x1c8)).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition c2A2_C : cfg := CFG [] [] [] [pcz_amset] [].
Definition c2A3_C : cfg := CFG [] [] [] [pcz_dinit_] [].

(** A2: the *destLen check, frame 48 := NF, s5 = *destLen, s8 = NF + 32, *destLen := 0, memset's arguments *)
Lemma c2_ea2 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF dlc dlen dst : Z),
  getr R 9 = zw FA -> getr R 26 = zw NF -> getr R 19 = zw dlc -> getr R 27 = zw (dlc / 2 ^ 3 + 2147450880) ->
  getr R 24 = zw dst -> 0 < dst < 2 ^ 47 ->
  AddrAU.img_hi <= FA -> FA + 56 <= 2 ^ 47 -> AddrAU.img_hi <= NF -> NF + 192 <= 2 ^ 47 ->
  AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> 0 <= dlen < 2 ^ 63 ->
  (FA + 56 <= dlc \/ dlc + 8 <= FA + 24) ->
  (FA + 32 <= dlc / 2 ^ 3 + 2147450880 \/ dlc / 2 ^ 3 + 2147450880 + 1 <= FA + 24) ->
  cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M dlc 8 dlen ->
  (forall x : word, FA + 24 <= bv_unsigned x < FA + 32 -> M x <> None) ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  rng RNG FA 56 -> rng RNG dlc 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_c2a1) M s6a_rom) (mkst R' (zw pcz_amset) M' s6a_rom)
    /\ getr R' 1 = zw pcz_c2ms_ret /\ getr R' 10 = zw (NF + 32 + 64) /\ getr R' 11 = zw 0 /\ getr R' 12 = zw 24
    /\ getr R' 21 = zw dlen /\ getr R' 24 = zw (NF + 32)
    /\ (forall q, reg_in q [1; 10; 11; 12; 21; 24]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (FA + 24) 8 dst /\ cell s6a_segs M' dlc 8 0
    /\ agree_out [(FA + 24, 8); (dlc, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA NF dlc dlen dst H9 H26 H19 H27 H24 Hdst HFA HFA2 HNF HNF2 Hd Hd2 Hd8 Hdl DfD DfS CSd Cd WF WD Rf Rd Rds.
  assert (Ei2 : AddrAU.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold pcz_c2a1, pcz_amset. symex_pc_lit.
  symexF s6a_segs c2A2_C 40%nat [false; true; false] [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0)]
    [(9, EVar 32%nat); (26, EVar 33%nat); (19, EVar 34%nat); (27, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880));
     (24, EVar 36%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47); (35%nat, 2 ^ 63); (36%nat, 2 ^ 47)]
    NoRegions [FA; NF; dlc; dlen; dst] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_compress2_z + 0x178))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2A2" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  do 6 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-C2A2" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|].
  split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** A3: deflateInit_'s arguments: the stream, the level, compress.c's version string, 112 *)
Lemma c2_ea3 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (NF : Z),
  getr R 24 = zw (NF + 32) -> 0 <= NF + 32 < 2 ^ 47 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_c2ms_ret) M s6a_rom) (mkst R' (zw pcz_dinit_) M s6a_rom)
    /\ getr R' 1 = zw pcz_c2di_ret /\ getr R' 10 = zw (NF + 32) /\ getr R' 11 = getr R 23
    /\ getr R' 12 = zw AddrAU.d_compress____str /\ getr R' 13 = zw 112
    /\ (forall q, reg_in q [1; 10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R NF H24 HNF.
  unfold pcz_c2ms_ret, pcz_dinit_. symex_pc_lit.
  symexF s6a_segs c2A3_C 20%nat (@nil bool) (@nil (option expr))
    [(24, EVar 32%nat)] [(32%nat, 2 ^ 47)]
    NoRegions [NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_compress2_z + 0x1b0))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2A3" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  do 5 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | match goal with |- ?G => idtac "REG-C2A3" k G end; fail ]
                 end|]).
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
