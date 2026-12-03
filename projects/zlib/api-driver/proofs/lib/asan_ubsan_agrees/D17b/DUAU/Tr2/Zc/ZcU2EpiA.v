(*                      AU PORT (                         , helper            the U2 chain;                   ,                       ):
   D17b/DUAU/Tr2/Zc/ZcU2EpiA.v from the 11-15 Both text D17b/Both/DUA/Zc/ZcU2EpiA.v (             , unreplayed; md5                                 ) by the Both route,
                     (TOOLS         ): port_r4 +            , retarget_r5 +                       's dis compare (      ): the
   zlib functions these walks step (uncompress2_z, uncompress2, uncompress, inflateInit_, inflateEnd, updatewindow) are EQUAL
   AU r2 vs 11-15 Both up to addresses.
   CHANGES beyond the tools' paths / names / values (decided with          ,       ; statements otherwise unchanged): the 11-15 image span -> the AU image span (2 premises); 5 closed-numeral Ei asserts deleted;       the u2X_C (62 + 38), u2WX_C (11 + 7) and 60-fuel u2W_C (13 + 13) walks by             , the wbytes_inside sentence one sentence per side goal (144) by          's                ; comments: the source's absolute addresses of the zlib 1.4 ASan listing (      ) written as <function>+<offset> of that listing.
   JT1: NO U2 text walks inflate (ZcU2LoopA2's pcz_infl = AddrAU.f_inflate is only the STOP address of the uncompress2 walks;
   inflate is used through its contract), so the inflate+0x4f4 .rodata object, the one AU / Both difference, is never read.
   DATA CHECK (                   (3);          's read-only tools over the AU r2 pin's unstripped twin and the 11-15 Both
   build,       ): the data the U2 walks and statements read are equal on both: fa_n, inflate_table.lbase / lext / dbase /
   dext BYTES-EQUAL (               ); uncompress2_z's two .rodata references (+0xcc the frame description, +0x1d4 the
   version string) STR-EQUAL (            ); its / uncompress2's / uncompress's .got loads SAME-SYM (                 ).
       inputs:          's AU Zc C2 / shared texts,          's J6BA/IbRt6a 000fccf3,          's J6BA/IbStk6a c0696d5e.
   QUALIFIER (the lead's short-qualifier rule,       ): the Ltac StepTac.vm_eval is written as OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.
   StepTac.vm_eval (AS.StepTac is a homonym in the closure). No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                           (10 patches). RE-WALKED on the both image: uncompress2_z's epilogue is the same code at + 0x1e8; the two wrappers test each pointer for NULL and 8-alignment before use (four more branch decisions in uncompress2's prologue, two more in uncompress's; the premises are the template's); the return pcs are uncompress2 + 0x80 and uncompress + 0x54. Every statement is the template's, word for word. *)
(* reloc14 06ec8c64ca8f9454558f55b202416ab1 *)
(* unit-d            (ZC on ASan, W5): uncompress2's ASan epilogue on the dsl ASan image (+0x214 .. +0x424), the fake
   path (frame 24 = NF <> 0): ZcCEpiA.c1_epi at uncompress2's frame, with NF's shadow in s8, NF in s9 and the fake
   frame read back from frame 24 (s1 = FA). The stream and buf out of scope (shadow bytes 4 .. 17 and 22 = f8), the
   frame's magic retired, the frame's 32 shadow bytes f5, the slot flag cleared through the flag pointer at NF + 248,
   sp = s0, the 13 restores, ret. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EpiA.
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
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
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

Local Ltac tside :=
  first [ zc_side
        | rewrite Z.pow_0_r, Z.mod_1_r; reflexivity
        | f_equal; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EpiA.land_m2_evenZ; assumption ].

(* zlib 1.4 (      ,           ): uncompress2_z's epilogue is at +0x1d8 (uncompress2_z+0x1d8). It tests the fake path on s2
   (x18 = NF) directly; 1.3.1 re-read NF from the frame word FA + 24. So u2_epi takes getr R 18 = zw F and no longer
   FA, its three FA premises, the FA + 24 cell and its footprint row (the shape of ZcC2EpiA.c2_epi). *)
(* BOTH (b3): + 0x1e8 (the template: + 0x1d8); the epilogue's code is the same *)
Definition pcz_u2rel : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_uncompress2_z + 0x1e8)).
(* the return: to the saved ra (symex var 37) *)
Definition u2X_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat] [] [].

Lemma u2_epi : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (SP F FL rc : Z)
                      (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi + 1024 <= SP <= 2 ^ 47 -> SP mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= F -> F + 256 <= 2 ^ 47 -> F mod 64 = 0 ->
  0 < FL < 2 ^ 47 -> 0 <= rc < 2 ^ 64 ->
  0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 -> 0 <= v8 < 2 ^ 64 -> 0 <= v9 < 2 ^ 64 -> 0 <= v18 < 2 ^ 64 ->
  0 <= v19 < 2 ^ 64 -> 0 <= v20 < 2 ^ 64 -> 0 <= v21 < 2 ^ 64 -> 0 <= v22 < 2 ^ 64 -> 0 <= v23 < 2 ^ 64 ->
  0 <= v24 < 2 ^ 64 -> 0 <= v25 < 2 ^ 64 -> 0 <= v26 < 2 ^ 64 -> 0 <= v27 < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (F + 248) 8 FL ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 8) 8 v1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 16) 8 v8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 24) 8 v9 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 32) 8 v18 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 40) 8 v19 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 48) 8 v20 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 56) 8 v21 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 64) 8 v22 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 72) 8 v23 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 80) 8 v24 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 88) 8 v25 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 96) 8 v26 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SP - 104) 8 v27 ->
  (F + 256 <= SP - 160 \/ SP <= F) -> (FL + 1 <= SP - 160 \/ SP <= FL) -> (FL + 1 <= F \/ F + 256 <= FL) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (SP - 160) 160 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng F 256 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FL 1 ->
  (forall x : word, F <= bv_unsigned x < F + 8 -> M x <> None) ->
  (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F + 32 -> M x <> None) ->
  (forall x : word, bv_unsigned x = FL -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP - 160) 160 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F 256 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F) 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FL 1 ->
  exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcz_u2rel) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v1) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v9 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v18 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v19
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v20 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v21 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v22 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v23 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v24
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v25 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v26 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v27
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 2; 8; 9; 10; 11; 12; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
    /\ (forall x : word, ~ (F <= bv_unsigned x < F + 8) -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F + 32) ->
          bv_unsigned x <> FL -> M' x = M x)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' FL 1 0
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R SP F FL rc v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 H8 H10 H24 H25 H18
    Hsp Hsp16 HF HF2 HF3 HFL Hrc Hv1 Hra2 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27
    C248 C1 C8 C9 C18 C19 C20 C21 C22 C23 C24' C25 C26 C27 DfN DfL DNL AmF AmN AmL WN WSN WFL
    Rf Rn Rns Rfl.
  assert (Ei2 : AddrAU.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  unfold zfsh in *.
  assert (NS : 0 <= F / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  pose proof (ZcC2EpiA.sh32_apart F (SP - 160) 160 (SP - 160) SP AmN AmF ltac:(lia) ltac:(lia) ltac:(lia)) as DSf.
  pose proof (ZcC2EpiA.sh32_apart F F 256 F (F + 256) AmN AmN ltac:(lia) ltac:(lia) ltac:(lia)) as DSN.
  pose proof (ZcC2EpiA.sh32_apart F FL 1 FL (FL + 1) AmN AmL ltac:(lia) ltac:(lia) ltac:(lia)) as DSL.
  replace (SP - 8) with (SP + -8) in C1 by lia. replace (SP - 16) with (SP + -16) in C8 by lia.
  replace (SP - 24) with (SP + -24) in C9 by lia. replace (SP - 32) with (SP + -32) in C18 by lia.
  replace (SP - 40) with (SP + -40) in C19 by lia. replace (SP - 48) with (SP + -48) in C20 by lia.
  replace (SP - 56) with (SP + -56) in C21 by lia. replace (SP - 64) with (SP + -64) in C22 by lia.
  replace (SP - 72) with (SP + -72) in C23 by lia. replace (SP - 80) with (SP + -80) in C24' by lia.
  replace (SP - 88) with (SP + -88) in C25 by lia. replace (SP - 96) with (SP + -96) in C26 by lia.
  replace (SP - 104) with (SP + -104) in C27 by lia.
  unfold pcz_u2rel. symex_pc_lit.
  symexF_open s6a_segs u2X_C 120%nat [false]
    [RVal (EVar 36%nat);
     RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
     RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat);
     RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat)]
    [(8, EVar 32%nat); (10, EVar 33%nat); (24, EVar 34%nat); (25, EVar 35%nat); (18, EVar 35%nat)]
    [(32%nat, 2 ^ 48); (33%nat, 2 ^ 64); (34%nat, 2 ^ 47); (35%nat, 2 ^ 47); (36%nat, 2 ^ 47);
     (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64);
     (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64);
     (49%nat, 2 ^ 64)]
    NoRegions [SP; rc; F / 2 ^ 3 + 2147450880; F; FL; v1; v8; v9; v18; v19; v20; v21; v22; v23; v24;
               v25; v26; v27] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_uncompress2_z + 0x1e8))) M s6a_rom) R' HR Hfr Hms.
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
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2EPI" G end.
  exists R'. eexists. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-U2EPI" T end; fail]|].
  do 15 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-U2EPI" k G end; fail ]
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

(* zlib 1.4 (              ,           ): the two wrappers over uncompress2_z on the ASan image.
   uncompress2 (uncompress2+0x0, a 64-byte frame): ra, s0 .. s3 saved at sp - 8 .. - 40; s0 = destLen, s1 = sourceLen,
   s2 / s3 = their shadow addresses; each shadow byte checked (0: no report) before its cell is read; the copies of
   *destLen / *sourceLen at sp - 48 / sp - 56, a1 / a3 pointing at them; jal uncompress2_z (ra = uncompress2 + 0x68).
   After the call: *sourceLen := its copy, then *destLen := its copy (each behind its shadow check), the restores,
   sp + 64, ret. uncompress (uncompress+0x0, a 48-byte frame): only destLen is a pointer; the value of sourceLen is stored at
   sp - 40 and a3 points at it (it is not written back); ra = uncompress + 0x48. *)
Definition pcz_u2zz : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_uncompress2_z.
Definition pcz_u2w : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_uncompress2.
(* BOTH (b3): the wrappers test each pointer for NULL and 8-alignment before use: uncompress2's call returns
   at + 0x80 (the template: + 0x68), uncompress's at + 0x54 (the template: + 0x48) *)
Definition pcz_u2wr : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_uncompress2 + 0x80)).
Definition pcz_uw : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_uncompress.
Definition pcz_uwr : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_uncompress + 0x54)).
Definition u2W_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [pcz_u2zz] [].

(** uncompress2's prologue, to uncompress2_z's entry *)
Lemma u2w_pro_a : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (sp dlc slc dlen slen : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw slc ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 64 -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> 0 <= dlen < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= slc -> slc + 8 <= 2 ^ 47 -> slc mod 8 = 0 -> 0 <= slen < 2 ^ 64 ->
  (sp <= dlc \/ dlc + 8 <= sp - 64) -> (sp <= slc \/ slc + 8 <= sp - 64) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M dlc 8 dlen ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (slc / 2 ^ 3 + 2147450880) 1 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M slc 8 slen ->
  (forall x : word, sp - 64 <= bv_unsigned x < sp -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 64) 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG slc 8 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (slc / 2 ^ 3 + 2147450880) 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcz_u2w) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcz_u2zz) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcz_u2wr /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 64) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw slc
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dlc / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (slc / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 48) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 56)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 2; 8; 9; 11; 13; 18; 19]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - 48) 8 dlen /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - 56) 8 slen
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - 8) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - 16) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - 24) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - 32) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - 40) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19))
    /\ (forall x : word, ~ (sp - 64 <= bv_unsigned x < sp) -> M' x = M x)
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R sp dlc slc dlen slen H2 H11 H13 Hsp Hsp' Hsp16 Hd Hd2 Hd8 Hdl Hs Hs2 Hs8 Hsl Dsep Ssep
    CSG CSV CDS CD CSS CS WF Rf Rd Rds Rs Rss Rimg.
  unfold HIGHMEM_LO in Hsp.
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  assert (SS : 0 <= slc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  let g2 := eval vm_compute in A_SHGOT in let v := eval vm_compute in A_SHVAR in
  change A_SHGOT with g2 in CSG; change A_SHVAR with v in CSG, CSV.
  unfold SHB in CSV.
  unfold pcz_u2w, pcz_u2zz. symex_pc_lit.
  let v := eval vm_compute in A_SHVAR in
  symexF_open s6a_segs u2W_C 60%nat [false; false; false; false; false; false]
    [RVal (ELit v); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat)]
    [(2, EVar 32%nat); (11, EVar 33%nat); (13, EVar 34%nat)]
    [(32%nat, 2 ^ 48); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64)]
    NoRegions [sp; dlc; slc; dlen; slen] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_uncompress2 + 0))) M s6a_rom) R' HR Hfr Hms.
  (*                 symexF open-assert split, 13 access + 13 range goals, one sentence each *)
  6: sxF_acc_pre. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc.
  13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc.
  7: try symexF_acc. 6: try symexF_acc. 5: sxF_sok_pre. 17: sxF_sok_one. 16: sxF_sok_one. 15: sxF_sok_one. 14: sxF_sok_one.
  13: sxF_sok_one. 12: sxF_sok_one. 11: sxF_sok_one. 10: sxF_sok_one. 9: sxF_sok_one. 8: sxF_sok_one. 7: sxF_sok_one.
  6: sxF_sok_one. 5: sxF_sok_one. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.
  all: try zc_side.
  (* BOTH (b3): the pointers' NULL and alignment checks *)
  all: try (rewrite land7_mod8 by lia; lia).
  all: try (rewrite bv_eqb_lit0_ne; lia).
  all: try (eapply rng_acc_litZ; [exact Rf | reflexivity | lia | lia]).
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2WPRO" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  do 8 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | match goal with |- ?G => idtac "REG-U2WPRO" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|].
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|].
  split.
  { intros x Hx. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** uncompress2's epilogue, from uncompress2_z's return (+0x68) *)
Definition u2WX_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat] [] [].

Lemma u2w_epi_a : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word)
                         (SPw dlc slc dl' sl' v1 v8 v9 v18 v19 : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPw -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw slc ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dlc / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (slc / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= SPw -> SPw + 64 <= 2 ^ 47 -> SPw mod 16 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= slc -> slc + 8 <= 2 ^ 47 -> slc mod 8 = 0 ->
  (SPw + 64 <= dlc \/ dlc + 8 <= SPw) -> (SPw + 64 <= slc \/ slc + 8 <= SPw) -> (slc + 8 <= dlc \/ dlc + 8 <= slc) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng slc 8 ->
  0 <= dl' < 2 ^ 64 -> 0 <= sl' < 2 ^ 64 -> 0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 -> 0 <= v8 < 2 ^ 64 ->
  0 <= v9 < 2 ^ 64 -> 0 <= v18 < 2 ^ 64 -> 0 <= v19 < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (slc / 2 ^ 3 + 2147450880) 1 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SPw + 16) 8 dl' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SPw + 8) 8 sl' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SPw + 56) 8 v1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SPw + 48) 8 v8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SPw + 40) 8 v9 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SPw + 32) 8 v18 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SPw + 24) 8 v19 ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  (forall x : word, slc <= bv_unsigned x < slc + 8 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SPw 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG slc 8 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (slc / 2 ^ 3 + 2147450880) 1 ->
  exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcz_u2wr) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v1) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (SPw + 64) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v9
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v18 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v19 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dl'
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 2; 8; 9; 11; 18; 19]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' dlc 8 dl' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' slc 8 sl'
    /\ (forall x : word, ~ (dlc <= bv_unsigned x < dlc + 8) -> ~ (slc <= bv_unsigned x < slc + 8) -> M' x = M x)
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R SPw dlc slc dl' sl' v1 v8 v9 v18 v19 H2 H8 H9 H18 H19 Hsp Hsp2 Hsp16 Hd Hd2 Hd8 Hs Hs2 Hs8
    Dsep Ssep DSsep AmD AmS Hdl Hsl Hv1 Hra2 Hv8 Hv9 Hv18 Hv19 CDS CSS C16 C8 C56 C48 C40 C32 C24 WD WS
    Rf Rd Rds Rs Rss.
  unfold HIGHMEM_LO in Hsp. unfold amem_rng, SHB, HIGHMEM_LO in AmD, AmS.
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  assert (SS : 0 <= slc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold pcz_u2wr. symex_pc_lit.
  symexF_open s6a_segs u2WX_C 60%nat [false; false]
    [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
     RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(2, EVar 32%nat); (8, EVar 33%nat); (9, EVar 34%nat); (18, EAdd (EShr (EVar 33%nat) 3) (ELit 2147450880));
     (19, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880))]
    [(32%nat, 2 ^ 48); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
     (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64)]
    NoRegions [SPw; dlc; slc; sl'; dl'; v1; v8; v9; v18; v19] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_uncompress2 + 0x80))) M s6a_rom) R' HR Hfr Hms.
  (*                 symexF open-assert split, 11 access + 7 range goals, one sentence each *)
  6: sxF_acc_pre. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc.
  11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
  5: sxF_sok_pre. 11: sxF_sok_one. 10: sxF_sok_one. 9: sxF_sok_one. 8: sxF_sok_one. 7: sxF_sok_one. 6: sxF_sok_one.
  5: sxF_sok_one. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.
  all: try tside.
  all: try (eapply rng_acc_litZ; [exact Rf | reflexivity | lia | lia]).
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2WEPI" G end.
  exists R'. eexists. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-U2WEPI" T end; fail]|].
  do 7 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | match goal with |- ?G => idtac "REG-U2WEPI" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|].
  split.
  { intros x Hx Hx'. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** uncompress's prologue (48-byte frame; sourceLen by value), to uncompress2_z's entry *)
Lemma uw_pro_a : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (sp dlc dlen : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 48 -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> 0 <= dlen < 2 ^ 64 ->
  (sp <= dlc \/ dlc + 8 <= sp - 48) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M dlc 8 dlen ->
  (forall x : word, sp - 48 <= bv_unsigned x < sp -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 48) 48 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcz_uw) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcz_u2zz) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcz_uwr /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 48) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dlc / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 40)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 2; 8; 9; 11; 13; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - 32) 8 dlen /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - 40) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - 8) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - 16) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (sp - 24) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9))
    /\ (forall x : word, ~ (sp - 48 <= bv_unsigned x < sp) -> M' x = M x)
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R sp dlc dlen H2 H11 Hsp Hsp' Hsp16 Hd Hd2 Hd8 Hdl Dsep CSG CSV CDS CD WF Rf Rd Rds Rimg.
  unfold HIGHMEM_LO in Hsp.
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  let g2 := eval vm_compute in A_SHGOT in let v := eval vm_compute in A_SHVAR in
  change A_SHGOT with g2 in CSG; change A_SHVAR with v in CSG, CSV.
  unfold SHB in CSV.
  unfold pcz_uw, pcz_u2zz. symex_pc_lit.
  let v := eval vm_compute in A_SHVAR in
  symexF s6a_segs u2W_C 40%nat [false; false; false]
    [RVal (ELit v); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 34%nat)]
    [(2, EVar 32%nat); (11, EVar 33%nat)]
    [(32%nat, 2 ^ 48); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64)]
    NoRegions [sp; dlc; dlen] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_uncompress + 0))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  (* BOTH (b3): the pointers' NULL and alignment checks *)
  all: try (rewrite land7_mod8 by lia; lia).
  all: try (rewrite bv_eqb_lit0_ne; lia).
  all: try (eapply rng_acc_litZ; [exact Rf | reflexivity | lia | lia]).
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-UWPRO" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  do 6 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | match goal with |- ?G => idtac "REG-UWPRO" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|].
  split.
  { intros x Hx. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** uncompress's epilogue, from uncompress2_z's return (+0x48): *destLen only *)
Definition uWX_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat] [] [].

Lemma uw_epi_a : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (SPw dlc dl' v1 v8 v9 : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPw -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dlc / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi + 1024 <= SPw -> SPw + 48 <= 2 ^ 47 -> SPw mod 16 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> (SPw + 48 <= dlc \/ dlc + 8 <= SPw) ->
  0 <= dl' < 2 ^ 64 -> 0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 -> 0 <= v8 < 2 ^ 64 -> 0 <= v9 < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SPw + 16) 8 dl' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SPw + 24) 8 v9 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SPw + 32) 8 v8 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (SPw + 40) 8 v1 ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG SPw 48 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dlc 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (dlc / 2 ^ 3 + 2147450880) 1 ->
  exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcz_uwr) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v1) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (SPw + 48) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v9
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dl'
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 2; 8; 9; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' dlc 8 dl'
    /\ (forall x : word, ~ (dlc <= bv_unsigned x < dlc + 8) -> M' x = M x)
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R SPw dlc dl' v1 v8 v9 H2 H8 H9 Hsp Hsp2 Hsp16 Hd Hd2 Hd8 Dsep Hdl Hv1 Hra2 Hv8 Hv9
    CDS C16 C24 C32 C40 WD Rf Rd Rds.
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold pcz_uwr. symex_pc_lit.
  symexF s6a_segs uWX_C 40%nat [false]
    [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(2, EVar 32%nat); (8, EVar 33%nat); (9, EAdd (EShr (EVar 33%nat) 3) (ELit 2147450880))]
    [(32%nat, 2 ^ 48); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64)]
    NoRegions [SPw; dlc; dl'; v1; v8; v9] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_uncompress + 0x54))) M s6a_rom) R' HR Hfr Hms.
  all: try tside.
  all: try (eapply rng_acc_litZ; [exact Rf | reflexivity | lia | lia]).
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-UWEPI" G end.
  exists R'. eexists. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-UWEPI" T end; fail]|].
  do 5 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | match goal with |- ?G => idtac "REG-UWEPI" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|].
  split.
  { intros x Hx. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
