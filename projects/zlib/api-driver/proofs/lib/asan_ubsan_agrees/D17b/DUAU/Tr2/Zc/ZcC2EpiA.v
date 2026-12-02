(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/DUA/Zc/ZcC2EpiA.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 compress2_z, compress2, compress, deflateInit_, deflateInit2_ and deflateEnd are
   EQUAL up to addresses to the 11-15 Both asan-ubsan build's (1064 / 132 / 136 / 28 / 2276 / 980 bytes, the same
   instruction counts; their 12 differing instructions are low halves of PC-relative pairs that name the same symbol +
   offset on both: the shadow .got slot, the stack-use-after-return flag's .got slot, z_errmsg's .got slot, zcalloc,
   zcfree, the frame description string and the version string (both STR-EQUAL), and one .rodata constant whose loaded
   value is equal); deflate and its block functions likewise (D6A/DeflApiF6a's header). __asan_memset is the runtime
   contract (Hypothesis AMEMSET), the stack-malloc call goes through J6BA/IbRt6a / IbStk6a (          /          ).
   CHANGES: the image range in its decimal spelling (no AU-FIXED row for it) written in AU-FIXED's form
   `rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)` (agreed with           for the U2 twins;                    
   the     form;     line with the publish) (c2w_pro_a, cw_pro_a); the 11-15 bound line(s) `Ei : <11-15 number> < AddrAU.img_hi` deleted (AddrAU.img_hi is a numeral
   notation, so on AU they are closed numeral facts; no sentence names Ei).
         the c2X_C symexF walk by the open-assert split (62 access + 38 range goals, as my placed ASan
   ZcC2EpiA) and the wbytes_inside side goals one sentence each (144, as there).
   Stale comment addresses of older listings written as symbol + offset, comment values in words (comments only). *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                           (6 patches). compress2_z's epilogue is the ASan code 8 bytes higher (+ 0x288 -> + 0x290). The two wrappers' prologues RE-WALKED on the both image (B:L93898 .. L93916, B:L93933 .. L93952): two UBSan checks of destLen's pointer (not NULL, 8-aligned) before the shadow read: two more branch decisions, closed by premises the ASan statements already have; their return addresses are compress2 + 0x4c and compress + 0x50. Every statement is the template's, word for word. The header's offsets are the template's and STALE. *)
(* reloc14 a801905ea8f2857eec78afae23211a4d *)
(* unit-d            (ZC on ASan, W1 block 2a): compress2's ASan epilogue on the dsl ASan image (+0x284 .. +0x3fc), the
   fake path (s2 = NF <> 0): the stream out of scope (shadow bytes 4 .. 17 = f8), the frame's magic retired
   (NF + 0 = the ASan retired-frame magic), the frame's 32 shadow bytes f5, the slot flag cleared through the flag pointer the frame
   keeps at NF + 248 (FrameA.fake_release_a's shape), sp = s0, the 13 restores, ret. Both exits reach +0x284 with
   a0 = the result: deflateInit_'s failure and the end after deflateEnd.           's ZIBA/IbEpiA.ib_epi at compress2's
   frame (the same 13 save offsets below s0). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import UbChkA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(*               speed (copied verbatim from my ASan ZcC2EpiA for                   ; statements unchanged): E1.SymEx2F.symexF word for word, but each of its six assert
   branches is left OPEN (idtac) and closed afterwards by one sentence per branch (sxF_* below = the branch tactics word
   for word), last goal first: `symexF_open .. . 6: sxF_acc. 5: sxF_sok. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.`
   (the open-assert split of                      ; no engine change). *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac sxF_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sxF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sxF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_sok_pre :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sxF_sok_one := try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_acc_pre := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma land_m2_evenZ : forall x, x mod 2 = 0 -> Z.land x (-2) = x.
Proof.
  intros x Hx. change (-2) with (Z.lnot (Z.ones 1)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  pose proof (Z.div_mod x 2 ltac:(lia)). lia.
Qed.

Local Ltac tside :=
  first [ zc_side
        | rewrite Z.pow_0_r, Z.mod_1_r; reflexivity
        | f_equal; apply land_m2_evenZ; assumption ].

(** the fake frame's 32 shadow bytes apart from an application range [P, P + n) *)
Lemma sh32_apart : forall N P n b c, amem_rng N 256 -> amem_rng P n -> P <= b -> c <= P + n -> b <= c ->
  c <= N / 2 ^ 3 + 2147450880 \/ N / 2 ^ 3 + 2147450912 <= b.
Proof.
  intros N P n b c HN HP H1 H2 H3. unfold amem_rng, SHB, HIGHMEM_LO in *.
  destruct HN as [HN|HN]; destruct HP as [HP|HP]; Z.div_mod_to_equations; lia.
Qed.

(* zlib 1.4 (      ,           ): compress2_z's epilogue starts at +0x288 (compress2_z + 0x288); its code is the 1.3.1 one
   (the same registers: s9 = NF's shadow, s10 = s2 = NF, s0 = the entry sp), so only the entry pc changes. *)
Definition pcz_c2rel : Z := (addr! (AddrAU.f_compress2_z + 0x290)).
(* the return: to the saved ra (symex var 37) *)
Definition c2X_C : cfg := CFG [] [] [EVar 37%nat] [] [].

Lemma c2_epi : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (SP F FL rc : Z)
                      (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Z),
  getr R 8 = zw SP -> getr R 10 = zw rc -> getr R 25 = zw (zfsh F) -> getr R 26 = zw F -> getr R 18 = zw F ->
  AddrAU.img_hi + 1024 <= SP <= 2 ^ 47 -> SP mod 16 = 0 -> AddrAU.img_hi <= F -> F + 256 <= 2 ^ 47 -> F mod 64 = 0 ->
  0 < FL < 2 ^ 47 -> 0 <= rc < 2 ^ 64 ->
  0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 -> 0 <= v8 < 2 ^ 64 -> 0 <= v9 < 2 ^ 64 -> 0 <= v18 < 2 ^ 64 ->
  0 <= v19 < 2 ^ 64 -> 0 <= v20 < 2 ^ 64 -> 0 <= v21 < 2 ^ 64 -> 0 <= v22 < 2 ^ 64 -> 0 <= v23 < 2 ^ 64 ->
  0 <= v24 < 2 ^ 64 -> 0 <= v25 < 2 ^ 64 -> 0 <= v26 < 2 ^ 64 -> 0 <= v27 < 2 ^ 64 ->
  cell s6a_segs M (F + 248) 8 FL ->
  cell s6a_segs M (SP - 8) 8 v1 -> cell s6a_segs M (SP - 16) 8 v8 -> cell s6a_segs M (SP - 24) 8 v9 ->
  cell s6a_segs M (SP - 32) 8 v18 -> cell s6a_segs M (SP - 40) 8 v19 -> cell s6a_segs M (SP - 48) 8 v20 ->
  cell s6a_segs M (SP - 56) 8 v21 -> cell s6a_segs M (SP - 64) 8 v22 -> cell s6a_segs M (SP - 72) 8 v23 ->
  cell s6a_segs M (SP - 80) 8 v24 -> cell s6a_segs M (SP - 88) 8 v25 -> cell s6a_segs M (SP - 96) 8 v26 ->
  cell s6a_segs M (SP - 104) 8 v27 ->
  (F + 256 <= SP - 160 \/ SP <= F) -> (FL + 1 <= SP - 160 \/ SP <= FL) -> (FL + 1 <= F \/ F + 256 <= FL) ->
  amem_rng (SP - 160) 160 -> amem_rng F 256 -> amem_rng FL 1 ->
  (forall x : word, F <= bv_unsigned x < F + 8 -> M x <> None) ->
  (forall x : word, zfsh F <= bv_unsigned x < zfsh F + 32 -> M x <> None) ->
  (forall x : word, bv_unsigned x = FL -> M x <> None) ->
  rng RNG (SP - 160) 160 -> rng RNG F 256 -> rng RNG (zfsh F) 32 -> rng RNG FL 1 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_c2rel) M s6a_rom) (mkst R' (zw v1) M' s6a_rom)
    /\ getr R' 10 = zw rc /\ getr R' 2 = zw SP
    /\ getr R' 1 = zw v1 /\ getr R' 8 = zw v8 /\ getr R' 9 = zw v9 /\ getr R' 18 = zw v18 /\ getr R' 19 = zw v19
    /\ getr R' 20 = zw v20 /\ getr R' 21 = zw v21 /\ getr R' 22 = zw v22 /\ getr R' 23 = zw v23 /\ getr R' 24 = zw v24
    /\ getr R' 25 = zw v25 /\ getr R' 26 = zw v26 /\ getr R' 27 = zw v27
    /\ (forall q, reg_in q [1; 2; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
          getr R' q = getr R q)
    /\ (forall x : word, ~ (F <= bv_unsigned x < F + 8) -> ~ (zfsh F <= bv_unsigned x < zfsh F + 32) ->
          bv_unsigned x <> FL -> M' x = M x)
    /\ cell s6a_segs M' FL 1 0
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R SP F FL rc v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 H8 H10 H25 H26 H18
    Hsp Hsp16 HF HF2 HF3 HFL Hrc Hv1 Hra2 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27
    C248 C1 C8 C9 C18 C19 C20 C21 C22 C23 C24 C25 C26 C27 DfN DfL DNL AmF AmN AmL WN WSN WFL
    Rf Rn Rns Rfl.
  assert (Ei2 : AddrAU.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  unfold zfsh in *.
  assert (NS : 0 <= F / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  (* the frame's 32 shadow bytes apart from the save area, the frame NF and the flag byte *)
  pose proof (sh32_apart F (SP - 160) 160 (SP - 160) SP AmN AmF ltac:(lia) ltac:(lia) ltac:(lia)) as DSf.
  pose proof (sh32_apart F F 256 F (F + 256) AmN AmN ltac:(lia) ltac:(lia) ltac:(lia)) as DSN.
  pose proof (sh32_apart F FL 1 FL (FL + 1) AmN AmL ltac:(lia) ltac:(lia) ltac:(lia)) as DSL.
  (* the save area's cells in the walk's address form *)
  replace (SP - 8) with (SP + -8) in C1 by lia. replace (SP - 16) with (SP + -16) in C8 by lia.
  replace (SP - 24) with (SP + -24) in C9 by lia. replace (SP - 32) with (SP + -32) in C18 by lia.
  replace (SP - 40) with (SP + -40) in C19 by lia. replace (SP - 48) with (SP + -48) in C20 by lia.
  replace (SP - 56) with (SP + -56) in C21 by lia. replace (SP - 64) with (SP + -64) in C22 by lia.
  replace (SP - 72) with (SP + -72) in C23 by lia. replace (SP - 80) with (SP + -80) in C24 by lia.
  replace (SP - 88) with (SP + -88) in C25 by lia. replace (SP - 96) with (SP + -96) in C26 by lia.
  replace (SP - 104) with (SP + -104) in C27 by lia.
  unfold pcz_c2rel. symex_pc_lit.
  symexF_open s6a_segs c2X_C 120%nat [false]
    [RVal (EVar 36%nat);
     RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
     RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat);
     RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat)]
    [(8, EVar 32%nat); (10, EVar 33%nat); (25, EVar 34%nat); (26, EVar 35%nat); (18, EVar 35%nat)]
    [(32%nat, 2 ^ 48); (33%nat, 2 ^ 64); (34%nat, 2 ^ 47); (35%nat, 2 ^ 47); (36%nat, 2 ^ 47);
     (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64);
     (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64);
     (49%nat, 2 ^ 64)]
    NoRegions [SP; rc; F / 2 ^ 3 + 2147450880; F; FL; v1; v8; v9; v18; v19; v20; v21; v22; v23; v24;
               v25; v26; v27] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_compress2_z + 0x290))) M s6a_rom) R' HR Hfr Hms.
  (*                 symexF open-assert split, 62 access + 38 range goals, one sentence each *)
  6: sxF_acc_pre. 67: try symexF_acc. 66: try symexF_acc. 65: try symexF_acc. 64: try symexF_acc. 63: try symexF_acc.
  62: try symexF_acc. 61: try symexF_acc. 60: try symexF_acc. 59: try symexF_acc. 58: try symexF_acc. 57: try symexF_acc.
  56: try symexF_acc. 55: try symexF_acc. 54: try symexF_acc. 53: try symexF_acc. 52: try symexF_acc. 51: try symexF_acc.
  50: try symexF_acc. 49: try symexF_acc. 48: try symexF_acc. 47: try symexF_acc. 46: try symexF_acc. 45: try symexF_acc.
  44: try symexF_acc. 43: try symexF_acc. 42: try symexF_acc. 41: try symexF_acc. 40: try symexF_acc. 39: try symexF_acc.
  38: try symexF_acc. 37: try symexF_acc. 36: try symexF_acc. 35: try symexF_acc. 34: try symexF_acc. 33: try symexF_acc.
  32: try symexF_acc. 31: try symexF_acc. 30: try symexF_acc. 29: try symexF_acc. 28: try symexF_acc. 27: try symexF_acc.
  26: try symexF_acc. 25: try symexF_acc. 24: try symexF_acc. 23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc.
  20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc.
  14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc.
  8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sxF_sok_pre. 42: sxF_sok_one. 41: sxF_sok_one.
  40: sxF_sok_one. 39: sxF_sok_one. 38: sxF_sok_one. 37: sxF_sok_one. 36: sxF_sok_one. 35: sxF_sok_one. 34: sxF_sok_one.
  33: sxF_sok_one. 32: sxF_sok_one. 31: sxF_sok_one. 30: sxF_sok_one. 29: sxF_sok_one. 28: sxF_sok_one. 27: sxF_sok_one.
  26: sxF_sok_one. 25: sxF_sok_one. 24: sxF_sok_one. 23: sxF_sok_one. 22: sxF_sok_one. 21: sxF_sok_one. 20: sxF_sok_one.
  19: sxF_sok_one. 18: sxF_sok_one. 17: sxF_sok_one. 16: sxF_sok_one. 15: sxF_sok_one. 14: sxF_sok_one. 13: sxF_sok_one.
  12: sxF_sok_one. 11: sxF_sok_one. 10: sxF_sok_one. 9: sxF_sok_one. 8: sxF_sok_one. 7: sxF_sok_one. 6: sxF_sok_one.
  5: sxF_sok_one. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.
  all: try tside.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2EPI" G end.
  exists R'. eexists. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-C2EPI" T end; fail]|].
  do 15 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-C2EPI" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split.
  { intros x X1 X2 X3. rewrite !wbytes_inside; [reflexivity | ..].
    (*                 one sentence per wbytes_inside side goal (144), as my ASan ZcC2EpiA *)
    144: rewrite ?length_Z_to_le_bytes; try lia. 143: rewrite ?length_Z_to_le_bytes; try lia.
    142: rewrite ?length_Z_to_le_bytes; try lia. 141: rewrite ?length_Z_to_le_bytes; try lia.
    140: rewrite ?length_Z_to_le_bytes; try lia. 139: rewrite ?length_Z_to_le_bytes; try lia.
    138: rewrite ?length_Z_to_le_bytes; try lia. 137: rewrite ?length_Z_to_le_bytes; try lia.
    136: rewrite ?length_Z_to_le_bytes; try lia. 135: rewrite ?length_Z_to_le_bytes; try lia.
    134: rewrite ?length_Z_to_le_bytes; try lia. 133: rewrite ?length_Z_to_le_bytes; try lia.
    132: rewrite ?length_Z_to_le_bytes; try lia. 131: rewrite ?length_Z_to_le_bytes; try lia.
    130: rewrite ?length_Z_to_le_bytes; try lia. 129: rewrite ?length_Z_to_le_bytes; try lia.
    128: rewrite ?length_Z_to_le_bytes; try lia. 127: rewrite ?length_Z_to_le_bytes; try lia.
    126: rewrite ?length_Z_to_le_bytes; try lia. 125: rewrite ?length_Z_to_le_bytes; try lia.
    124: rewrite ?length_Z_to_le_bytes; try lia. 123: rewrite ?length_Z_to_le_bytes; try lia.
    122: rewrite ?length_Z_to_le_bytes; try lia. 121: rewrite ?length_Z_to_le_bytes; try lia.
    120: rewrite ?length_Z_to_le_bytes; try lia. 119: rewrite ?length_Z_to_le_bytes; try lia.
    118: rewrite ?length_Z_to_le_bytes; try lia. 117: rewrite ?length_Z_to_le_bytes; try lia.
    116: rewrite ?length_Z_to_le_bytes; try lia. 115: rewrite ?length_Z_to_le_bytes; try lia.
    114: rewrite ?length_Z_to_le_bytes; try lia. 113: rewrite ?length_Z_to_le_bytes; try lia.
    112: rewrite ?length_Z_to_le_bytes; try lia. 111: rewrite ?length_Z_to_le_bytes; try lia.
    110: rewrite ?length_Z_to_le_bytes; try lia. 109: rewrite ?length_Z_to_le_bytes; try lia.
    108: rewrite ?length_Z_to_le_bytes; try lia. 107: rewrite ?length_Z_to_le_bytes; try lia.
    106: rewrite ?length_Z_to_le_bytes; try lia. 105: rewrite ?length_Z_to_le_bytes; try lia.
    104: rewrite ?length_Z_to_le_bytes; try lia. 103: rewrite ?length_Z_to_le_bytes; try lia.
    102: rewrite ?length_Z_to_le_bytes; try lia. 101: rewrite ?length_Z_to_le_bytes; try lia.
    100: rewrite ?length_Z_to_le_bytes; try lia. 99: rewrite ?length_Z_to_le_bytes; try lia.
    98: rewrite ?length_Z_to_le_bytes; try lia. 97: rewrite ?length_Z_to_le_bytes; try lia.
    96: rewrite ?length_Z_to_le_bytes; try lia. 95: rewrite ?length_Z_to_le_bytes; try lia.
    94: rewrite ?length_Z_to_le_bytes; try lia. 93: rewrite ?length_Z_to_le_bytes; try lia.
    92: rewrite ?length_Z_to_le_bytes; try lia. 91: rewrite ?length_Z_to_le_bytes; try lia.
    90: rewrite ?length_Z_to_le_bytes; try lia. 89: rewrite ?length_Z_to_le_bytes; try lia.
    88: rewrite ?length_Z_to_le_bytes; try lia. 87: rewrite ?length_Z_to_le_bytes; try lia.
    86: rewrite ?length_Z_to_le_bytes; try lia. 85: rewrite ?length_Z_to_le_bytes; try lia.
    84: rewrite ?length_Z_to_le_bytes; try lia. 83: rewrite ?length_Z_to_le_bytes; try lia.
    82: rewrite ?length_Z_to_le_bytes; try lia. 81: rewrite ?length_Z_to_le_bytes; try lia.
    80: rewrite ?length_Z_to_le_bytes; try lia. 79: rewrite ?length_Z_to_le_bytes; try lia.
    78: rewrite ?length_Z_to_le_bytes; try lia. 77: rewrite ?length_Z_to_le_bytes; try lia.
    76: rewrite ?length_Z_to_le_bytes; try lia. 75: rewrite ?length_Z_to_le_bytes; try lia.
    74: rewrite ?length_Z_to_le_bytes; try lia. 73: rewrite ?length_Z_to_le_bytes; try lia.
    72: rewrite ?length_Z_to_le_bytes; try lia. 71: rewrite ?length_Z_to_le_bytes; try lia.
    70: rewrite ?length_Z_to_le_bytes; try lia. 69: rewrite ?length_Z_to_le_bytes; try lia.
    68: rewrite ?length_Z_to_le_bytes; try lia. 67: rewrite ?length_Z_to_le_bytes; try lia.
    66: rewrite ?length_Z_to_le_bytes; try lia. 65: rewrite ?length_Z_to_le_bytes; try lia.
    64: rewrite ?length_Z_to_le_bytes; try lia. 63: rewrite ?length_Z_to_le_bytes; try lia.
    62: rewrite ?length_Z_to_le_bytes; try lia. 61: rewrite ?length_Z_to_le_bytes; try lia.
    60: rewrite ?length_Z_to_le_bytes; try lia. 59: rewrite ?length_Z_to_le_bytes; try lia.
    58: rewrite ?length_Z_to_le_bytes; try lia. 57: rewrite ?length_Z_to_le_bytes; try lia.
    56: rewrite ?length_Z_to_le_bytes; try lia. 55: rewrite ?length_Z_to_le_bytes; try lia.
    54: rewrite ?length_Z_to_le_bytes; try lia. 53: rewrite ?length_Z_to_le_bytes; try lia.
    52: rewrite ?length_Z_to_le_bytes; try lia. 51: rewrite ?length_Z_to_le_bytes; try lia.
    50: rewrite ?length_Z_to_le_bytes; try lia. 49: rewrite ?length_Z_to_le_bytes; try lia.
    48: rewrite ?length_Z_to_le_bytes; try lia. 47: rewrite ?length_Z_to_le_bytes; try lia.
    46: rewrite ?length_Z_to_le_bytes; try lia. 45: rewrite ?length_Z_to_le_bytes; try lia.
    44: rewrite ?length_Z_to_le_bytes; try lia. 43: rewrite ?length_Z_to_le_bytes; try lia.
    42: rewrite ?length_Z_to_le_bytes; try lia. 41: rewrite ?length_Z_to_le_bytes; try lia.
    40: rewrite ?length_Z_to_le_bytes; try lia. 39: rewrite ?length_Z_to_le_bytes; try lia.
    38: rewrite ?length_Z_to_le_bytes; try lia. 37: rewrite ?length_Z_to_le_bytes; try lia.
    36: rewrite ?length_Z_to_le_bytes; try lia. 35: rewrite ?length_Z_to_le_bytes; try lia.
    34: rewrite ?length_Z_to_le_bytes; try lia. 33: rewrite ?length_Z_to_le_bytes; try lia.
    32: rewrite ?length_Z_to_le_bytes; try lia. 31: rewrite ?length_Z_to_le_bytes; try lia.
    30: rewrite ?length_Z_to_le_bytes; try lia. 29: rewrite ?length_Z_to_le_bytes; try lia.
    28: rewrite ?length_Z_to_le_bytes; try lia. 27: rewrite ?length_Z_to_le_bytes; try lia.
    26: rewrite ?length_Z_to_le_bytes; try lia. 25: rewrite ?length_Z_to_le_bytes; try lia.
    24: rewrite ?length_Z_to_le_bytes; try lia. 23: rewrite ?length_Z_to_le_bytes; try lia.
    22: rewrite ?length_Z_to_le_bytes; try lia. 21: rewrite ?length_Z_to_le_bytes; try lia.
    20: rewrite ?length_Z_to_le_bytes; try lia. 19: rewrite ?length_Z_to_le_bytes; try lia.
    18: rewrite ?length_Z_to_le_bytes; try lia. 17: rewrite ?length_Z_to_le_bytes; try lia.
    16: rewrite ?length_Z_to_le_bytes; try lia. 15: rewrite ?length_Z_to_le_bytes; try lia.
    14: rewrite ?length_Z_to_le_bytes; try lia. 13: rewrite ?length_Z_to_le_bytes; try lia.
    12: rewrite ?length_Z_to_le_bytes; try lia. 11: rewrite ?length_Z_to_le_bytes; try lia.
    10: rewrite ?length_Z_to_le_bytes; try lia. 9: rewrite ?length_Z_to_le_bytes; try lia.
    8: rewrite ?length_Z_to_le_bytes; try lia. 7: rewrite ?length_Z_to_le_bytes; try lia.
    6: rewrite ?length_Z_to_le_bytes; try lia. 5: rewrite ?length_Z_to_le_bytes; try lia.
    4: rewrite ?length_Z_to_le_bytes; try lia. 3: rewrite ?length_Z_to_le_bytes; try lia.
    2: rewrite ?length_Z_to_le_bytes; try lia. 1: rewrite ?length_Z_to_le_bytes; try lia. }
  split; [zc_cthru|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(* zlib 1.4 (              ,           ): the two 32-byte wrappers over compress2_z on the ASan image. compress2
   (compress2 + 0x0): sp - 32; ra, s0, s1 saved at sp - 8 / - 16 / - 24; s0 = destLen, s1 = its shadow address (the shadow
   base through its .got slot, as in compress2_z's prologue); the shadow byte checked (0: no report); *destLen copied
   to sp - 32; a1 = sp - 32; jal compress2_z (ra = compress2 + 0x40). compress (compress + 0x0) is the same with li a4,-1
   before the call (ra = compress + 0x44). After the call: the shadow byte checked again, the copy stored back to
   *destLen, the three restores, sp + 32, ret. *)
Definition pcz_c2w : Z := AddrAU.f_compress2.
Definition pcz_c2wr : Z := (addr! (AddrAU.f_compress2 + 0x4c)).
Definition pcz_cw : Z := AddrAU.f_compress.
Definition pcz_cwr : Z := (addr! (AddrAU.f_compress + 0x50)).
Definition c2W_C : cfg := CFG [] [] [] [pcz_c2] [].

(** compress2's prologue, to compress2_z's entry *)
Lemma c2w_pro_a : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (sp dlc dlen : Z),
  getr R 2 = zw sp -> getr R 11 = zw dlc ->
  HIGHMEM_LO <= sp - 32 -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> 0 <= dlen < 2 ^ 64 ->
  (sp <= dlc \/ dlc + 8 <= sp - 32) ->
  cell s6a_segs M A_SHGOT 8 A_SHVAR -> cell s6a_segs M A_SHVAR 8 SHB ->
  cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M dlc 8 dlen ->
  (forall x : word, sp - 32 <= bv_unsigned x < sp -> M x <> None) ->
  rng RNG (sp - 32) 32 -> rng RNG dlc 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_c2w) M s6a_rom) (mkst R' (zw pcz_c2) M' s6a_rom)
    /\ getr R' 1 = zw pcz_c2wr /\ getr R' 2 = zw (sp - 32) /\ getr R' 8 = zw dlc
    /\ getr R' 9 = zw (dlc / 2 ^ 3 + 2147450880) /\ getr R' 11 = zw (sp - 32)
    /\ (forall q, reg_in q [1; 2; 8; 9; 11; 15]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (sp - 32) 8 dlen
    /\ cell s6a_segs M' (sp - 24) 8 (bv_unsigned (getr R 9))
    /\ cell s6a_segs M' (sp - 16) 8 (bv_unsigned (getr R 8))
    /\ cell s6a_segs M' (sp - 8) 8 (bv_unsigned (getr R 1))
    /\ (forall x : word, ~ (sp - 32 <= bv_unsigned x < sp) -> M' x = M x)
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R sp dlc dlen H2 H11 Hsp Hsp' Hsp16 Hd Hd2 Hd8 Hdl Dsep CSG CSV CDS CD WF Rf Rd Rds Rimg.
  unfold HIGHMEM_LO in Hsp.
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  let g2 := eval vm_compute in A_SHGOT in let v := eval vm_compute in A_SHVAR in
  change A_SHGOT with g2 in CSG; change A_SHVAR with v in CSG, CSV.
  unfold SHB in CSV.
  unfold pcz_c2w, pcz_c2. symex_pc_lit.
  let v := eval vm_compute in A_SHVAR in
  symexF s6a_segs c2W_C 40%nat [false; false; false]
    [RVal (ELit v); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 34%nat)]
    [(2, EVar 32%nat); (11, EVar 33%nat)]
    [(32%nat, 2 ^ 48); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64)]
    NoRegions [sp; dlc; dlen] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_compress2 + 0))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  (* BOTH (b3): the alignment check of destLen's pointer *)
  all: try (rewrite land7_mod8 by lia; lia).
  all: try (eapply rng_acc_litZ; [exact Rf | reflexivity | lia | lia]).
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2WPRO" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  do 5 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | match goal with |- ?G => idtac "REG-C2WPRO" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|].
  split.
  { intros x Hx. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** compress2's epilogue, from compress2_z's return (+0x40) *)
Definition c2WX_C : cfg := CFG [] [] [EVar 35%nat] [] [].

Lemma c2w_epi_a : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (SPw dlc dl' v1 v8 v9 : Z),
  getr R 2 = zw SPw -> getr R 8 = zw dlc -> getr R 9 = zw (dlc / 2 ^ 3 + 2147450880) ->
  AddrAU.img_hi + 1024 <= SPw -> SPw + 32 <= 2 ^ 47 -> SPw mod 16 = 0 ->
  AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> (SPw + 32 <= dlc \/ dlc + 8 <= SPw) ->
  0 <= dl' < 2 ^ 64 -> 0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 -> 0 <= v8 < 2 ^ 64 -> 0 <= v9 < 2 ^ 64 ->
  cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 ->
  cell s6a_segs M SPw 8 dl' -> cell s6a_segs M (SPw + 8) 8 v9 -> cell s6a_segs M (SPw + 16) 8 v8 ->
  cell s6a_segs M (SPw + 24) 8 v1 ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  rng RNG SPw 32 -> rng RNG dlc 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_c2wr) M s6a_rom) (mkst R' (zw v1) M' s6a_rom)
    /\ getr R' 1 = zw v1 /\ getr R' 2 = zw (SPw + 32) /\ getr R' 8 = zw v8 /\ getr R' 9 = zw v9
    /\ getr R' 11 = zw dl'
    /\ (forall q, reg_in q [1; 2; 8; 9; 11]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' dlc 8 dl'
    /\ (forall x : word, ~ (dlc <= bv_unsigned x < dlc + 8) -> M' x = M x)
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R SPw dlc dl' v1 v8 v9 H2 H8 H9 Hsp Hsp2 Hsp16 Hd Hd2 Hd8 Dsep Hdl Hv1 Hra2 Hv8 Hv9
    CDS C0 C8 C16 C24 WD Rf Rd Rds.
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold pcz_c2wr. symex_pc_lit.
  symexF s6a_segs c2WX_C 40%nat [false]
    [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(2, EVar 32%nat); (8, EVar 33%nat); (9, EAdd (EShr (EVar 33%nat) 3) (ELit 2147450880))]
    [(32%nat, 2 ^ 48); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64)]
    NoRegions [SPw; dlc; dl'; v1; v8; v9] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_compress2 + 0x4c))) M s6a_rom) R' HR Hfr Hms.
  all: try tside.
  all: try (eapply rng_acc_litZ; [exact Rf | reflexivity | lia | lia]).
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2WEPI" G end.
  exists R'. eexists. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-C2WEPI" T end; fail]|].
  do 5 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | match goal with |- ?G => idtac "REG-C2WEPI" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|].
  split.
  { intros x Hx. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** compress's prologue (compress2's with li a4,-1 before the call), to compress2_z's entry *)
Lemma cw_pro_a : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (sp dlc dlen : Z),
  getr R 2 = zw sp -> getr R 11 = zw dlc ->
  HIGHMEM_LO <= sp - 32 -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> 0 <= dlen < 2 ^ 64 ->
  (sp <= dlc \/ dlc + 8 <= sp - 32) ->
  cell s6a_segs M A_SHGOT 8 A_SHVAR -> cell s6a_segs M A_SHVAR 8 SHB ->
  cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M dlc 8 dlen ->
  (forall x : word, sp - 32 <= bv_unsigned x < sp -> M x <> None) ->
  rng RNG (sp - 32) 32 -> rng RNG dlc 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_cw) M s6a_rom) (mkst R' (zw pcz_c2) M' s6a_rom)
    /\ getr R' 1 = zw pcz_cwr /\ getr R' 2 = zw (sp - 32) /\ getr R' 8 = zw dlc
    /\ getr R' 9 = zw (dlc / 2 ^ 3 + 2147450880) /\ getr R' 11 = zw (sp - 32) /\ getr R' 14 = Z_to_bv 64 (-1)
    /\ (forall q, reg_in q [1; 2; 8; 9; 11; 14; 15]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (sp - 32) 8 dlen
    /\ cell s6a_segs M' (sp - 24) 8 (bv_unsigned (getr R 9))
    /\ cell s6a_segs M' (sp - 16) 8 (bv_unsigned (getr R 8))
    /\ cell s6a_segs M' (sp - 8) 8 (bv_unsigned (getr R 1))
    /\ (forall x : word, ~ (sp - 32 <= bv_unsigned x < sp) -> M' x = M x)
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R sp dlc dlen H2 H11 Hsp Hsp' Hsp16 Hd Hd2 Hd8 Hdl Dsep CSG CSV CDS CD WF Rf Rd Rds Rimg.
  unfold HIGHMEM_LO in Hsp.
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  let g2 := eval vm_compute in A_SHGOT in let v := eval vm_compute in A_SHVAR in
  change A_SHGOT with g2 in CSG; change A_SHVAR with v in CSG, CSV.
  unfold SHB in CSV.
  unfold pcz_cw, pcz_c2. symex_pc_lit.
  let v := eval vm_compute in A_SHVAR in
  symexF s6a_segs c2W_C 40%nat [false; false; false]
    [RVal (ELit v); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 34%nat)]
    [(2, EVar 32%nat); (11, EVar 33%nat)]
    [(32%nat, 2 ^ 48); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64)]
    NoRegions [sp; dlc; dlen] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_compress + 0))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  (* BOTH (b3): the alignment check of destLen's pointer *)
  all: try (rewrite land7_mod8 by lia; lia).
  all: try (eapply rng_acc_litZ; [exact Rf | reflexivity | lia | lia]).
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CWPRO" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  do 6 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u | apply bv_eq; reflexivity
                         | match goal with |- ?G => idtac "REG-CWPRO" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|].
  split.
  { intros x Hx. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** compress's epilogue (compress2's code at compress + 0x44) *)
Lemma cw_epi_a : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (SPw dlc dl' v1 v8 v9 : Z),
  getr R 2 = zw SPw -> getr R 8 = zw dlc -> getr R 9 = zw (dlc / 2 ^ 3 + 2147450880) ->
  AddrAU.img_hi + 1024 <= SPw -> SPw + 32 <= 2 ^ 47 -> SPw mod 16 = 0 ->
  AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> (SPw + 32 <= dlc \/ dlc + 8 <= SPw) ->
  0 <= dl' < 2 ^ 64 -> 0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 -> 0 <= v8 < 2 ^ 64 -> 0 <= v9 < 2 ^ 64 ->
  cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 ->
  cell s6a_segs M SPw 8 dl' -> cell s6a_segs M (SPw + 8) 8 v9 -> cell s6a_segs M (SPw + 16) 8 v8 ->
  cell s6a_segs M (SPw + 24) 8 v1 ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  rng RNG SPw 32 -> rng RNG dlc 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_cwr) M s6a_rom) (mkst R' (zw v1) M' s6a_rom)
    /\ getr R' 1 = zw v1 /\ getr R' 2 = zw (SPw + 32) /\ getr R' 8 = zw v8 /\ getr R' 9 = zw v9
    /\ getr R' 11 = zw dl'
    /\ (forall q, reg_in q [1; 2; 8; 9; 11]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' dlc 8 dl'
    /\ (forall x : word, ~ (dlc <= bv_unsigned x < dlc + 8) -> M' x = M x)
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R SPw dlc dl' v1 v8 v9 H2 H8 H9 Hsp Hsp2 Hsp16 Hd Hd2 Hd8 Dsep Hdl Hv1 Hra2 Hv8 Hv9
    CDS C0 C8 C16 C24 WD Rf Rd Rds.
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold pcz_cwr. symex_pc_lit.
  symexF s6a_segs c2WX_C 40%nat [false]
    [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(2, EVar 32%nat); (8, EVar 33%nat); (9, EAdd (EShr (EVar 33%nat) 3) (ELit 2147450880))]
    [(32%nat, 2 ^ 48); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64)]
    NoRegions [SPw; dlc; dl'; v1; v8; v9] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_compress + 0x50))) M s6a_rom) R' HR Hfr Hms.
  all: try tside.
  all: try (eapply rng_acc_litZ; [exact Rf | reflexivity | lia | lia]).
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CWEPI" G end.
  exists R'. eexists. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-CWEPI" T end; fail]|].
  do 5 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | match goal with |- ?G => idtac "REG-CWEPI" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|].
  split.
  { intros x Hx. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
