(* reloc14 4a02cb2f48daf1454228d324dff356e0 *)
(*            (ZIB_A, the entry, part 1,           ): inflateBack's prologue on the dsl ASan image (g-residue's
                   , +0x0 .. +0x7c), the ASan twin of               's first stretch: the 576-byte save area with its
   13 saves (0(sp - 576) = 0), s0 = sp, s1 = (sp - 576) realigned to 32 (FA), in() to FA + 432, s2 = out, s3 = out_desc,
   s9 = in_desc, s4 = strm, s8 = the shadow base (through its .got slot), the use-after-return flag read through its
   .got slot (1: StackA.uar_on), a0 = 64, and the call to __asan_stack_malloc_0 with sp = FA. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(*      (           's recipe, applied by           as helper under             ): TEXT-LOCAL symexF_open =
   E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins, Hvb, Hfb, Hsok, Hacc) are left OPEN; the
   main branch finishes in the same sentence. Goals after it: 1 sc, 2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal;
   closed LAST FIRST, one sentence each, with the branch tactics word for word. The engine is unchanged (    (1)). *)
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

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(** __asan_stack_malloc_0's entry and the return point after the call *)
Definition pcb_sm0 : Z := AddrA.f___asan_stack_malloc_0.
Definition pcb_ret0 : Z := (addr! (AddrA.f_inflateBack + 0x80)).
Definition ibP_C : cfg := CFG [] [] [] [pcb_sm0] [].

Lemma ib_pro_a : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (sp : Z),
  getr R 2 = zw sp -> AddrA.img_hi + 1024 <= sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  cell s6a_segs M RtCellsA.A_UARGOT 8 StackA.A_UAR -> cell s6a_segs M StackA.A_UAR 4 1 ->
  cell s6a_segs M A_SHGOT 8 A_SHVAR -> cell s6a_segs M A_SHVAR 8 SHB ->
  (forall x : word, fa_of sp <= bv_unsigned x < sp -> M x <> None) ->
  rng RNG (fa_of sp) (sp - fa_of sp) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_ib) M s6a_rom) (mkst R' (zw pcb_sm0) M' s6a_rom)
    /\ getr R' 1 = zw pcb_ret0 /\ getr R' 2 = zw (fa_of sp) /\ getr R' 8 = zw sp /\ getr R' 9 = zw (fa_of sp)
    /\ getr R' 10 = zw 64 /\ getr R' 25 = zw SHB
    (* zlib 1.4 (unit-d           , walk-internal): `mv s2,a3; mv s4,a4; mv s6,a0; mv s10,a1` (out, out_desc, strm,
       in) and `sd a2,432(s1)` (in_desc to the frame) at + 0x48 .. + 0x70. OLD (s1's carry): `getr R' 25 = getr R 12`
       (s9 is the shadow base, stated just above) and frame 432 = a1; NEW: `getr R' 26 = getr R 11`, frame 432 = a2 *)
    /\ getr R' 18 = getr R 13 /\ getr R' 20 = getr R 14 /\ getr R' 22 = getr R 10 /\ getr R' 26 = getr R 11
    /\ (forall q, reg_in q [1; 2; 8; 9; 10; 11; 12; 18; 20; 22; 25; 26]%bv = false -> getr R' q = getr R q)
    /\ (forall r o, In (r, o) ib_saved -> cell s6a_segs M' (sp - IB_SAVE + o) 8 (bv_unsigned (getr R (Z_to_bv 5 r))))
    /\ cell s6a_segs M' (fa_of sp + 432) 8 (bv_unsigned (getr R 12))
    /\ (forall x : word, ~ (fa_of sp <= bv_unsigned x < sp) -> M' x = M x)
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R sp H2 Hsp Hsp16 CUG CU CSG CSV WF Rf Rimg.
  pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
  assert (Fl : Z.land (sp + -576) (-32) = fa_of sp) by (unfold fa_of, IB_SAVE; f_equal; lia).
  (* the four runtime cells' addresses as literals (computed from their AddrA names, so any image set works) *)
  let ugt := eval vm_compute in RtCellsA.A_UARGOT in
  let uar := eval vm_compute in StackA.A_UAR in
  let shg := eval vm_compute in A_SHGOT in
  let shv := eval vm_compute in A_SHVAR in
  let uar4 := eval vm_compute in (StackA.A_UAR + 4) in
  assert (Ei : uar4 < AddrA.img_hi) by (vm_compute; reflexivity);
  assert (E1 : RtCellsA.A_UARGOT = ugt) by reflexivity; assert (E2 : StackA.A_UAR = uar) by reflexivity;
  assert (E3 : A_SHGOT = shg) by reflexivity; assert (E4 : A_SHVAR = shv) by reflexivity;
  rewrite E1, E2 in CUG; rewrite E2 in CU; rewrite E3, E4 in CSG; rewrite E4 in CSV; unfold SHB in CSV;
  unfold IB_SAVE in *;
  unfold pcb_ib, pcb_sm0; symex_pc_lit;
  (*       the engine run in one sentence, its six obligations one sentence each, last first *)
  symexF_open s6a_segs ibP_C 40%nat [false]
    [RVal (ELit uar); RVal (ELit shv); RVal (ELit 1); RVal (ELit 2147450880)]
    [(2, EVar 32%nat)]
    [(32%nat, 2 ^ 48)]
    NoRegions [sp] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0))) M s6a_rom) R' HR Hfr Hms.
  6: obF_acc.
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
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
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; first [reflexivity | apply zw_u]|].
  split; [intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity|].
  split.
  { intros r o Hin. cbn in Hin.
    (* r2,      (          for             ): the 13 saves of ib_saved one sentence each (the one `repeat` sentence took
       3.3 s u) *)
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
    contradiction. }
  split; [cthru|].
  split.
  { intros x Hx. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
