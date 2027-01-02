(* reloc14 dab7d2644a0b67608d754bffb88402cb *)
(*            (ZIB_A, inf_leave,           ): inflateBack's inf_leave on the dsl ASan image (g-residue's
                   , +0x2768 .. +0x27ec), the ASan twin of               's walks, in three pieces:
   - lv_out: left < wsize: wsize through its shadow check, out_desc, &avail_in into s2, the window pointer through its
     shadow check, and the call out(out_desc, window, wsize - left) (jalr frame 296);
   - lv_skip: left >= wsize: straight to the strm stores (a1 = strm);
   - lv_back: back from out(): a1 = strm, s6 = s3 (ret's END-twin) when out() refused;
   - lv_tail: strm->next_in = next (s7) and strm->avail_in = have (s5), each under its shadow check, to the epilogue's
     frame loads (+0x27ec).
   zlib 1.4 (unit-d           ,                      on the 1.4 image from + 0x2764 / + 0x27ac / + 0x27b4): the pcs
   are + 0x2764 .. + 0x27dc; the frame slots are 1.4's (IbCtx6a.ib_fslots): out 184, out_desc 176, &avail_in 256,
   &window 312 and its shadow 304, left 392 (read twice on out()'s path), strm's shadow 248 (1.3.1: 296 / 160 / 248 /
   272 / 264 / 400 / 240). strm is no longer loaded from the frame (1.3.1: `ld a1,312(s1)`): the tail stores through
   s6 = x22 = strm. Out() refused: ret's register s3 = x19 takes its END-twin from s8 = x24. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZIBA Require Import IbEntA2 IbEpiA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(*      (           's recipe, applied by           as helper under             ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF
   word for word, except that its six assertions (Hsc, Hpins, Hvb, Hfb, Hsok, Hacc) are left OPEN; the main branch finishes in
   the same sentence. Goals after it: 1 sc, 2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal; closed LAST FIRST, one sentence
   each, with the branch tactics word for word. The engine is unchanged (    (1)). *)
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
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.

Definition pcb_lvret : Z := (addr! (AddrA.f_inflateBack + 0x27ac)).   (* out()'s return point *)
Definition pcb_lvst : Z := (addr! (AddrA.f_inflateBack + 0x27b4)).    (* the strm stores *)
Definition ibLa_C : cfg := CFG [] [] [] [AddrA.f_ib_out] [].
Definition ibLs_C : cfg := CFG [] [] [] [pcb_lvst] [].
Definition ibLt_C : cfg := CFG [] [] [] [pcb_epi0] [].

(** left < wsize: to out()'s entry, a0 = out_desc, a1 = window, a2 = wsize - left, ra = +0x27ac, s2 = &avail_in *)
Lemma lv_out : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S CP ZP W ws left : Z),
  getr R 9 = zw FA ->
  AddrA.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> 0 < S -> S + 7176 <= 2 ^ 47 -> 0 <= CP < 2 ^ 63 -> 0 <= ZP -> ZP + 112 <= 2 ^ 47 ->
  0 <= W < 2 ^ 63 -> 0 < ws < 2 ^ 31 -> 0 <= left < ws ->
  cell s6a_segs M (FA + 320) 8 (shadow_of (S + 72)) -> cell s6a_segs M (FA + 328) 8 (S + 72) ->
  cell s6a_segs M (FA + 184) 8 AddrA.f_ib_out -> cell s6a_segs M (FA + 176) 8 CP ->
  cell s6a_segs M (FA + 256) 8 (ZP + 8) -> cell s6a_segs M (FA + 392) 8 left ->
  cell s6a_segs M (FA + 304) 8 (shadow_of (S + 88)) -> cell s6a_segs M (FA + 312) 8 (S + 88) ->
  shz0 s6a_segs M S 7176 -> cell s6a_segs M (S + 72) 4 ws -> cell s6a_segs M (S + 88) 8 W ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcb_leave) M s6a_rom) (mkst R' (zw AddrA.f_ib_out) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw W /\ getr R' 12 = zw (ws - left) /\ getr R' 1 = zw pcb_lvret
    /\ getr R' 18 = zw (ZP + 8)
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S CP ZP W ws left H9 HFA HFA2 HS HS2 HCP HZP HZP2 HW Hws Hl C320 C328 C184 C176 C256 C392 C304 C312
    S0 Cws CW Rf Rs Rss.
  assert (Ei : (addr! (AddrA.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrA.img_hi) by (vm_compute; reflexivity).
  rewrite !ShadowSym.shadow_of_div in C320, C304. unfold SHB in *.
  assert (B60 : 0 <= (S + 72) / 2 ^ 3 < 2 ^ 45) by (clear - HS HS2; Z.div_mod_to_equations; lia).
  assert (B72 : 0 <= (S + 88) / 2 ^ 3 < 2 ^ 45) by (clear - HS HS2; Z.div_mod_to_equations; lia).
  unfold pcb_leave, pcb_lvret. symex_pc_lit.
  (* 1.4 loads: 320 sh, its byte, 328, wsize, 184 out, 176 out_desc, 256 &avail_in, 312 &window, 392 left, 304 sh,
     its byte, the window; the second 392 is a repeat (no value) *)
  (*       the engine run in one sentence, its six obligations one sentence each (symexF as one sentence: 2.2 s u) *)
  symexF_open s6a_segs ibLa_C 60%nat [false; false; false]
    [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit AddrA.f_ib_out);
     RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0);
     RVal (EVar 42%nat)]
    [(9, EVar 32%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 48); (35%nat, 2 ^ 48); (36%nat, 2 ^ 31); (37%nat, 2 ^ 63);
     (38%nat, 2 ^ 63); (39%nat, 2 ^ 48); (40%nat, 2 ^ 31); (41%nat, 2 ^ 48); (42%nat, 2 ^ 63)]
    NoRegions [FA; S; (S + 72) / 2 ^ 3 + 2147450880; S + 72; ws; CP; ZP + 8; S + 88; left;
               (S + 88) / 2 ^ 3 + 2147450880; W] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x2764))) M s6a_rom) R' HR Hfr Hms.
  6: obF_acc.
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try sh_rd.
  all: try (apply sh_lt64; lia).
  all: try (lazymatch goal with |- @ex _ _ => fail | |- context [_ / 2 ^ 3] => clear - HS HS2 HZP HZP2; Z.div_mod_to_equations; lia end).
  all: try ent_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LVA" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LVA" T end; fail]|].
  do 5 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia
                         | f_equal; rewrite ?szwrap64_32_small, ?szwrap32_small by lia; lia
                         | match goal with |- ?G => idtac "REG-LVA" k G end; fail ]
                 end|]).
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** left >= wsize: past out() to the strm stores (zlib 1.4: strm stays in s6, no load) *)
Lemma lv_skip : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S CP ZP ws left : Z),
  getr R 9 = zw FA ->
  AddrA.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> 0 < S -> S + 7176 <= 2 ^ 47 -> 0 <= CP < 2 ^ 63 -> 0 <= ZP ->
  ZP + 112 <= 2 ^ 47 -> 0 < ws < 2 ^ 31 -> ws <= left < 2 ^ 63 ->
  cell s6a_segs M (FA + 320) 8 (shadow_of (S + 72)) -> cell s6a_segs M (FA + 328) 8 (S + 72) ->
  cell s6a_segs M (FA + 184) 8 AddrA.f_ib_out -> cell s6a_segs M (FA + 176) 8 CP ->
  cell s6a_segs M (FA + 256) 8 (ZP + 8) -> cell s6a_segs M (FA + 392) 8 left ->
  cell s6a_segs M (FA + 312) 8 (S + 88) ->
  shz0 s6a_segs M S 7176 -> cell s6a_segs M (S + 72) 4 ws ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcb_leave) M s6a_rom) (mkst R' (zw pcb_lvst) M s6a_rom)
    /\ getr R' 18 = zw (ZP + 8)
    /\ (forall q, reg_in q [10; 11; 12; 13; 14; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S CP ZP ws left H9 HFA HFA2 HS HS2 HCP HZP HZP2 Hws Hl C320 C328 C184 C176 C256 C392 C312
    S0 Cws Rf Rs Rss.
  assert (Ei : (addr! (AddrA.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrA.img_hi) by (vm_compute; reflexivity).
  rewrite !ShadowSym.shadow_of_div in C320. unfold SHB in *.
  assert (B60 : 0 <= (S + 72) / 2 ^ 3 < 2 ^ 45) by (clear - HS HS2; Z.div_mod_to_equations; lia).
  unfold pcb_leave, pcb_lvst. symex_pc_lit.
  (* 1.4 loads: 320 sh, its byte, 328, wsize, 184 out, 176 out_desc, 256 &avail_in, 312 &window, 392 left *)
  symexF s6a_segs ibLs_C 60%nat [false; true]
    [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit AddrA.f_ib_out);
     RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(9, EVar 32%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 48); (35%nat, 2 ^ 48); (36%nat, 2 ^ 31); (37%nat, 2 ^ 63);
     (38%nat, 2 ^ 63); (39%nat, 2 ^ 48); (40%nat, 2 ^ 63)]
    NoRegions [FA; S; (S + 72) / 2 ^ 3 + 2147450880; S + 72; ws; CP; ZP + 8; S + 88; left] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x2764))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_rd.
  all: try (apply sh_lt64; lia).
  all: try (lazymatch goal with |- @ex _ _ => fail | |- context [_ / 2 ^ 3] =>
              clear - HS HS2 HZP HZP2; Z.div_mod_to_equations; lia end).
  all: try ent_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LVS" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LVS" T end; fail]|].
  do 1 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-LVS" k G end; fail ]
                 end|]).
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** back from out(): out() refused (a0 = 1): s3 = s8 (zlib 1.4: no strm load; 1.3.1 loaded a1 from frame 312) *)
Lemma lv_back : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA : Z) (stop : bool),
  getr R 9 = zw FA -> getr R 10 = zw (if stop then 1 else 0) ->
  AddrA.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcb_lvret) M s6a_rom) (mkst R' (zw pcb_lvst) M s6a_rom)
    /\ getr R' 19 = (if stop then getr R 24 else getr R 19)
    /\ (forall q, reg_in q [19]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA stop H9 H10 HFA HFA2 Rf.
  assert (Ei : (addr! (AddrA.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrA.img_hi) by (vm_compute; reflexivity).
  unfold pcb_lvret, pcb_lvst. symex_pc_lit.
  destruct stop.
  - symexF s6a_segs ibLs_C 20%nat [false] (@nil (option expr))
      [(9, EVar 32%nat); (10, ELit 1)]
      [(32%nat, 2 ^ 47)]
      NoRegions [FA] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x27ac))) M s6a_rom) R' HR Hfr Hms.
    all: try ent_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LVB1" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; first [reflexivity | idtac "REG-LVB1"; fail]|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symexF s6a_segs ibLs_C 20%nat [true] (@nil (option expr))
      [(9, EVar 32%nat); (10, ELit 0)]
      [(32%nat, 2 ^ 47)]
      NoRegions [FA] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x27ac))) M s6a_rom) R' HR Hfr Hms.
    all: try ent_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LVB0" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    split; [first [apply Hfr; reflexivity | symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity]|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the strm stores: next_in = next, avail_in = have, each under its shadow check *)
Lemma lv_tail : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP NX nxt hv : Z),
  getr R 9 = zw FA -> getr R 22 = zw ZP -> getr R 18 = zw (ZP + 8) -> getr R 23 = zw NX -> getr R 25 = zw SHB ->
  getr R 21 = zw hv ->
  AddrA.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> 0 < ZP -> ZP + 112 <= 2 ^ 47 -> ZP mod 8 = 0 ->
  AddrA.img_hi <= NX -> NX + 8 <= 2 ^ 47 -> 0 <= nxt < 2 ^ 64 -> 0 <= hv < 2 ^ 31 ->
  (NX + 8 <= ZP \/ ZP + 112 <= NX) -> amem_rng ZP 112 ->
  cell s6a_segs M (FA + 248) 8 (shadow_of ZP) -> shz0 s6a_segs M ZP 112 -> cell s6a_segs M NX 8 nxt ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 12 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG ZP 112 -> rng RNG NX 8 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_lvst) M s6a_rom) (mkst R' (zw pcb_epi0) M' s6a_rom)
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' ZP 8 nxt /\ cell s6a_segs M' (ZP + 8) 4 hv
    /\ agree_out [(ZP, 12)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA ZP NX nxt hv H9 H22 H18 H23 H25 H21 HFA HFA2 HZ HZ2 HZ8 HNX HNX2 Hnx Hhv DNZ AmZ C248 Z0 CNX WZ
    Rf Rz Rnx Rzs.
  assert (Ei : (addr! (AddrA.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrA.img_hi) by (vm_compute; reflexivity).
  rewrite !ShadowSym.shadow_of_div in C248. unfold SHB in *.
  assert (BZ : 0 <= ZP / 2 ^ 3 < 2 ^ 45) by (clear - HZ HZ2; Z.div_mod_to_equations; lia).
  unfold pcb_lvst, pcb_epi0. symex_pc_lit.
  symexF s6a_segs ibLt_C 40%nat [false; false]
    [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0)]
    [(9, EVar 32%nat); (22, EVar 33%nat); (18, EVar 34%nat); (23, EVar 35%nat); (25, ELit 2147450880);
     (21, EVar 38%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47); (35%nat, 2 ^ 47); (36%nat, 2 ^ 48); (37%nat, 2 ^ 64);
     (38%nat, 2 ^ 31)]
    NoRegions [FA; ZP; ZP + 8; NX; ZP / 2 ^ 3 + 2147450880; nxt; hv] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x27b4))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_rd.
  all: try (apply sh_lt64; lia).
  all: try (lazymatch goal with |- @ex _ _ => fail | |- context [_ / 2 ^ 3] =>
              clear - HZ HZ2 HZ8 AmZ; unfold amem_rng, SHB, HIGHMEM_LO in AmZ; Z.div_mod_to_equations; lia end).
  all: try ent_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LVT" G end.
  exists R'. eexists. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LVT" T end; fail]|].
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [ent_cthru|]. split; [ent_cthru|].
  split; [ent_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
