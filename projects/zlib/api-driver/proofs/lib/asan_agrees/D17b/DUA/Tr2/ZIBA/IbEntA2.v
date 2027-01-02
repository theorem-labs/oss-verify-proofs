(* reloc14 4a46f7fccde6a3307cea313664f5da7f *)
(*            (ZIB_A, the entry, part 2a,           ): inflateBack's entry after __asan_stack_malloc_0 returned a
   fake frame NF (g-residue's                 , the fake path: a0 <> 0), from +0x80 to the test of next_in (+0x210),
   in three walks (a symbolic run's cost grows fast with its length, so each is about 30 instructions):
   - A1 +0x80 .. +0x114: frame 464 = NF, `next`'s frame header (magic, descriptor, pc), its 8 shadow bytes (f1 x4, 00,
     f3 x3), s6 = -2;
   - A2 +0x114 .. +0x1b8: strm / state non-NULL under their shadow checks, msg = 0, frame 184 / 376 / 368 / 208 / 256 /
     56 / 200, mode = TYPE;
   - A3 +0x1b8 .. +0x210: last = 0, whave = 0, frame 304 / 240, next = strm->next_in at NF + 32 (s7), a0 = &avail_in,
     frame 104 / 96 / 88.
   Each walk states the cells it writes and agree_out over the exact ranges it writes. The callees' sp stays FA (the
   fake frame is not on the real stack). Also the separation lemmas the entry's walks share.
   zlib 1.4 (unit-d           , paths by                      from + 0x80 / + 0x114 / + 0x1b8: T / TTTTTT / TT; the
   three cut points are the 1.3.1 ones): A1 keeps NF in a4 / a5 (x14 / x15; 1.3.1: x14 / x16); A2 also tests strm and
   state for NULL (s6 = strm, a7 = state) and writes frames 192 / 368 / 360 / 216 / 272 / 64 / 208 (1.3.1: 184 / 376 /
   368 / 208 / 256 / 56 / 200); A3 reads state from a7 and strm from s6 and writes frames 280 / 248 / 112 / 104 / 96
   (1.3.1: 304 / 240 / 104 / 96 / 88). The slot numbers are IbCtx6a.ib_fslots'. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZIBA Require Import IbEntA1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IbEntA2 () := KReplay.lz_vm "#$DfC99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C8!wDT8PropExec4getrK!w=D1!w=>Z!vp/!tj-4True01C!t'@4BvWf!yUV2E1:SymEx2Expr2zwC;!zAUD17b3DUA3Tr27ShadowA3SHBC<!sra4ZIBA7IbEntA24nfshC56Stdlib6ZArith6BinInt1Z2le!sB<3add!sC=pow!s|>t!ww@1!yc83and!y~;or00!w%dLayoutA8amem_rng!wzk4shz0!w{c3D6A6Segs6a8s6a_segs!zWY6MemRel4cellK!#3M:3nat!|G4!sE2!|JB;bv_unsignedC!x?8notK!#4vB2!#7c`3rng!zc=divK!#4f:1!#6a;:comparison!#8?-!sL>2!uv88eq_ind_r!#6:9x00I!us`7mstepsF!#7&amkst!#3zo6pcb_a2!{yn7s6a_rom!tup7pcb_mid!xw<4bool00!}=Y9!#8n$Tac6reg_in!y`<4lis!}C?!sF%1K!tuA2!#4}j9s!s-$_of!#4-_9!s7$_out!v~=prod!|q>!sF%1!~><7div_mo!#:D=mul!sC<6modulo!sF<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!un4!#4%$!#=Q<>pow!u1$nonneg!#4-7!#AV$0!sj<:pow!sf+!sJ&9micr!u%$:ZM!s1';!s_%!y6$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL5!sOK7!uFN1!s{K4!sO67EnvRing3Pol!#FnA!#J;<!#30$!wJ76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vBC7!sQ'0C!su;5eKin!#7]=uni!t\?4kind!wt8!t|35!sJF4K!uHL1!xf>5PExpr!yZF3Op2!x38!sp2!#9F=!v>$!t8J5!t8E7!vDF7!t<I!v@F!uqF!w}G6!yt<8B!sJ&!sH6!~Y-CZ!sT$Checker_sound!#=9A1!sxA=!sx0!sR6!|y&4f!{d5!#7z$5False!#M[-!#WL50!#IM@5bv_eq!#FO76!#FO$!u\,5Lists7ListDef6Forall02I!#>vX!#Ag$8sidecond!#BWZ!sn+c_denot!#CEb3mkEC!xG;3app!#DNcNoVals!smc2F!#F$c3F0'K!x'i3!sn`6region01K!#Z:b4expr0:!snj3!snj2!snj1!wtj5!snj1K!#bt?5Instr;branch_!sX%!#P4f9!#L%$Sym<sh_apart_sub!#`gded!tmq6sh0_rd!#T]^3rdn!#YLC1!#gD:?!s<26BvBase=bytes_le_to_Z!#9q59SatDivModCZ_div!#J8%!s,&!#Kp<add_0_r!#PX_<cell_read_a!#M'<6of_n!sF>9mod_small!uU6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#\:8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z!xw8!t~2app!#HV;3nat!#U4-!#>l81!#=|_9scs!#=}h=!t^%_o!xg$!#am73and!t~[!t7,7pins_okI!#8Qh!#N4F3!#5`dvv!unc8vb_go!#@we8f!soj7rg!so$!#F-_!#@9&!#F+`7flat_ok!#E?<snd!t0`6sok!t/@f!#g+q7sh_lt64!#:%J>Riscv!sE+8store_ok!xTc>symex_!su'!#MO2Peano2l!#^I54Znat5Nat2Z6inj_le!#5fA7!#90%!#:B<to!#:B?3!#@C[!|+-!{;&!|+W!#mr,6acc_in!ska<rng_acc_litZ!uOY7!uO%F7accs!x|\!sl'8run_accsC=!{Pn3FXG6ibA3_C!x+c4RVal!skc;entry_state!~N<6length!vna<!|j$F!#XL%!#4M^9sym!u$%01!#76`s!ut$00K!slg!tZa!uK-!#8m`3run!#9V`reg!|M]!v3+_r!$#}[!#<e,changed!sndsr_pins!uJ`5sr_i!#<Hainv!vyc4s_pc!sh`9mem!#G0^!v-+_log!#QWU7CatExec6wbytes!#Q7RZ_to_le_!sc$!$';9x01!$&G;tra!xxb6sr_ge!v\[!#Qa$@cell_write_other!#B0cJ6BA7IbLib6a7!t+%s!wd^D!#8D$_!w50!ui`:in_frang!snb=!yN%_inside!uYWStoreOk<!so&grows!#Z]p=!$%Q'_div".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** two ranges with no common point are apart, as an interval disjunction (IbIn6a's ptw_iv) *)
Lemma iv_apart : forall a n b m, 0 < n -> 0 < m ->
  (forall x, a <= x < a + n -> ~ (b <= x < b + m)) -> a + n <= b \/ b + m <= a.
Proof.
  intros a n b m Hn Hm H.
  destruct (Z_lt_le_dec b a) as [L|L].
  - pose proof (H a ltac:(lia)). lia.
  - destruct (Z_lt_le_dec b (a + n)) as [L2|L2]; [|lia].
    exfalso. apply (H b); lia.
Qed.

(** the shadow byte of x and the 8 shadow bytes of a 32-aligned 64-byte frame N that x misses are apart *)
Lemma sh_or : forall x N, N mod 32 = 0 -> (x < N \/ N + 64 <= x) ->
  x / 2 ^ 3 + 2147450881 <= N / 2 ^ 3 + 2147450880 \/ N / 2 ^ 3 + 2147450888 <= x / 2 ^ 3 + 2147450880.
Proof. intros x N HN Hx. Z.div_mod_to_equations. lia. Qed.

(** the 8 shadow bytes of a 64-byte client frame N and a piece [b, c) of a client range are apart (DUA/LayoutA) *)
Lemma sh8_apart : forall N P n b c, amem_rng N 64 -> amem_rng P n -> P <= b -> c <= P + n -> b <= c ->
  c <= N / 2 ^ 3 + 2147450880 \/ N / 2 ^ 3 + 2147450888 <= b.
Proof.
  intros N P n b c HN HP H1 H2 H3. unfold amem_rng, SHB, HIGHMEM_LO in *.
  destruct HN as [HN|HN]; destruct HP as [HP|HP]; Z.div_mod_to_equations; lia.
Qed.

(** a shadow address of a client range below 2 ^ 47 is far below 2 ^ 64 *)
Lemma sh_lt64 : forall x, 0 <= x <= 2 ^ 47 -> x / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof. intros x Hx. Z.div_mod_to_equations. lia. Qed.

Definition pcb_a1 : Z := (addr! (AddrA.f_inflateBack + 0x114)).
Definition pcb_a2 : Z := (addr! (AddrA.f_inflateBack + 0x1b8)).
Definition pcb_mid : Z := (addr! (AddrA.f_inflateBack + 0x210)).

(** NF's shadow base, as the walks compute it *)
Definition nfsh (NF : Z) : Z := NF / 2 ^ 3 + 2147450880.


Ltac ent_side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(* a cell value as the walk computed it: shadow addresses in the `x / 2 ^ 3 + SHB` form *)
Ltac ent_vq := first [ reflexivity | lia | (rewrite ?ShadowSym.shadow_of_div; unfold SHB; first [reflexivity | lia]) ].
(* down a store chain: past a write that misses the cell (tried first), or the write of the cell, or a premise *)
Ltac ent_cthru :=
  lazymatch goal with
  | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
      first [ apply cell_write_other; [ent_cthru | lia | lia | lia | rewrite ?length_Z_to_le_bytes; lia
                                      | rewrite ?length_Z_to_le_bytes; lia]
            | apply cell_ws; [lia | ent_vq | lia | lia] ]
  | |- cell _ _ _ _ _ => assumption
  end.
(* agree_out over a chain whose every write lies in the list *)
Ltac ent_agree :=
  intros x Hx; cbn [in_franges] in Hx; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity.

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
(*      (           ): TEXT-LOCAL fast path for symexF's access goals, through E1/SymEx2F's documented hook
   symexF_acc_hook0 (redefined with ::=, #[local]: importers keep the engine's own fail). For an access at address a it
   tries only the rng facts whose base occurs in a and whose form (shadow or not) matches a's, and runs each arithmetic side
   goal first over an EMPTY context (the address terms are linear in the block base and constants), then over the whole
   context. When it fails, symexF_acc's own search runs as before, so every access the engine closed is still closed. *)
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

Definition ibA1_C : cfg := CFG [] [] [] [pcb_a1] [].
Definition ibA2_C : cfg := CFG [] [] [] [pcb_a2] [].
Definition ibA3_C : cfg := CFG [] [] [] [pcb_mid] [].

(** A1: frame 464 = NF, `next`'s frame header and shadow, s6 = -2 *)
Lemma ib_ea1 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF : Z),
  getr R 9 = zw FA -> getr R 10 = zw NF -> getr R 25 = zw SHB ->
  AddrA.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> AddrA.img_hi <= NF -> NF + 64 <= 2 ^ 47 -> NF mod 32 = 0 ->
  (NF + 64 <= FA \/ FA + 472 <= NF) -> (nfsh NF + 8 <= FA \/ FA + 472 <= nfsh NF) ->
  (nfsh NF + 8 <= NF \/ NF + 64 <= nfsh NF) ->
  (forall x : word, FA + 464 <= bv_unsigned x < FA + 472 -> M x <> None) ->
  (forall x : word, NF <= bv_unsigned x < NF + 24 -> M x <> None) ->
  (forall x : word, nfsh NF <= bv_unsigned x < nfsh NF + 8 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG NF 64 -> rng RNG (NF / 2 ^ 3 + 2147450880) 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_ret0) M s6a_rom) (mkst R' (zw pcb_a1) M' s6a_rom)
    /\ getr R' 15 = zw NF /\ getr R' 14 = zw NF /\ getr R' 13 = zw (nfsh NF) /\ getr R' 19 = zw (-2)
    /\ (forall q, reg_in q [10; 11; 12; 13; 14; 15; 19]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (FA + 464) 8 NF /\ cell s6a_segs M' (nfsh NF + 4) 1 0
    /\ agree_out [(FA + 464, 8); (NF, 24); (nfsh NF, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA NF H9 H10 H24 HFA HFA2 HNF HNF2 HNF3 DfN DfS DNS WF WN WS Rf Rn Rns.
  assert (Ei : (addr! (AddrA.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrA.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  unfold nfsh, SHB in *.
  assert (NS : 0 <= NF / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold pcb_ret0, pcb_a1. symex_pc_lit.
  (*       the engine run in one sentence, its six obligations one sentence each, last first *)
  symexF_open s6a_segs ibA1_C 40%nat [true] (@nil (option expr))
    [(9, EVar 32%nat); (10, EVar 33%nat); (25, ELit 2147450880)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47)]
    NoRegions [FA; NF] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x80))) M s6a_rom) R' HR Hfr Hms.
  6: obF_acc.
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try ent_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-A1" G end.
  exists R'. eexists. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-A1" T end; fail]|].
  do 4 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-A1" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [ent_cthru|]. split; [ent_cthru|].
  split; [ent_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** A2: strm and state under their shadow checks, msg = 0, seven frame slots, mode = TYPE *)
Lemma ib_ea2 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP S : Z),
  getr R 9 = zw FA -> getr R 22 = zw ZP -> getr R 25 = zw SHB ->
  AddrA.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> 0 < ZP -> ZP + 112 <= 2 ^ 47 -> 0 < S -> S + 7176 <= 2 ^ 47 ->
  (ZP + 112 <= FA \/ FA + 472 <= ZP) -> (S + 7176 <= FA \/ FA + 472 <= S) -> (ZP + 112 <= S \/ S + 7176 <= ZP) ->
  amem_rng FA 472 -> amem_rng ZP 112 -> amem_rng S 7176 ->
  shz0 s6a_segs M ZP 112 -> shz0 s6a_segs M S 7176 -> cell s6a_segs M (ZP + 56) 8 S ->
  (forall x : word, FA <= bv_unsigned x < FA + 472 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG ZP 112 -> rng RNG S 7176 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_a1) M s6a_rom) (mkst R' (zw pcb_a2) M' s6a_rom)
    /\ getr R' 17 = zw S /\ getr R' 16 = zw (ZP + 48)
    /\ (forall q, reg_in q [10; 11; 12; 17; 16]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (FA + 192) 8 (shadow_of (ZP + 48)) /\ cell s6a_segs M' (FA + 368) 8 (S + 8)
    /\ cell s6a_segs M' (FA + 360) 8 (shadow_of (S + 8)) /\ cell s6a_segs M' (FA + 216) 8 (S + 12)
    /\ cell s6a_segs M' (FA + 272) 8 BAD /\ cell s6a_segs M' (FA + 64) 8 TYPE
    /\ cell s6a_segs M' (FA + 208) 8 (shadow_of (S + 12))
    /\ cell s6a_segs M' (ZP + 48) 8 0 /\ cell s6a_segs M' (S + 8) 4 TYPE
    /\ agree_out [(FA + 192, 8); (ZP + 48, 8); (FA + 368, 8); (FA + 360, 8); (FA + 216, 8); (FA + 272, 8);
                  (FA + 64, 8); (S + 8, 4); (FA + 208, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA ZP S H9 H20 H24 HFA HFA2 HZ HZ2 HS HS2 DfZ DfS DZS AmF AmZ AmS Z0 S0 CS WF WZ WS Rf Rz Rs Rzs Rss.
  assert (Ei : (addr! (AddrA.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrA.img_hi) by (vm_compute; reflexivity).
  rewrite !ShadowSym.shadow_of_div. unfold SHB in *.
  unfold pcb_a1, pcb_a2. symex_pc_lit.
  (*       the engine run in one sentence, its six obligations one sentence each, last first *)
  symexF_open s6a_segs ibA2_C 60%nat [true; true; true; true; true; true]
    [RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)]
    [(9, EVar 32%nat); (22, EVar 33%nat); (25, ELit 2147450880)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47)]
    NoRegions [FA; ZP; S] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x114))) M s6a_rom) R' HR Hfr Hms.
  6: obF_acc.
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try sh_rd.
  all: try (apply (sh_apart_sub ZP 112 FA 472 _ _ _ AmZ AmF); lia).
  all: try (apply (sh_apart_sub S 7176 FA 472 _ _ _ AmS AmF); lia).
  all: try (apply (sh_apart_sub S 7176 ZP 112 _ _ _ AmS AmZ); lia).
  all: try (apply (sh_apart_sub S 7176 S 7176 _ _ _ AmS AmS); lia).
  all: try (apply (sh_apart_sub ZP 112 ZP 112 _ _ _ AmZ AmZ); lia).
  all: try (apply sh_lt64; lia).
  all: try ent_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-A2" G end.
  exists R'. eexists. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-A2" T end; fail]|].
  do 2 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-A2" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr Z0 S0 CS Rf Rz Rs Rzs Rss.
  do 9 (split; [first [ent_cthru | match goal with |- ?G => idtac "CELL-A2" G end; fail]|]).
  split; [ent_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** A3: last = 0, whave = 0, two frame slots, next = strm->next_in, a0 = &avail_in, frame 104 / 96 / 88 *)
Lemma ib_ea3 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP S NF NIN : Z),
  getr R 9 = zw FA -> getr R 17 = zw S -> getr R 22 = zw ZP -> getr R 25 = zw SHB -> getr R 14 = zw NF ->
  getr R 15 = zw NF -> getr R 13 = zw (nfsh NF) ->
  AddrA.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> 0 < ZP -> ZP + 112 <= 2 ^ 47 -> 0 < S -> S + 7176 <= 2 ^ 47 ->
  AddrA.img_hi <= NF -> NF + 64 <= 2 ^ 47 -> 0 <= NIN < 2 ^ 63 ->
  (ZP + 112 <= FA \/ FA + 472 <= ZP) -> (S + 7176 <= FA \/ FA + 472 <= S) -> (ZP + 112 <= S \/ S + 7176 <= ZP) ->
  (NF + 64 <= FA \/ FA + 472 <= NF) -> (ZP + 112 <= NF \/ NF + 64 <= ZP) -> (S + 7176 <= NF \/ NF + 64 <= S) ->
  amem_rng FA 472 -> amem_rng ZP 112 -> amem_rng S 7176 ->
  shz0 s6a_segs M ZP 112 -> shz0 s6a_segs M S 7176 -> cell s6a_segs M ZP 8 NIN ->
  (forall x : word, FA <= bv_unsigned x < FA + 472 -> M x <> None) ->
  (forall x : word, S + 12 <= bv_unsigned x < S + 16 -> M x <> None) ->
  (forall x : word, S + 76 <= bv_unsigned x < S + 80 -> M x <> None) ->
  (forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG ZP 112 -> rng RNG S 7176 -> rng RNG NF 64 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_a2) M s6a_rom) (mkst R' (zw pcb_mid) M' s6a_rom)
    /\ getr R' 5 = zw (S + 76) /\ getr R' 11 = zw NIN /\ getr R' 23 = zw (NF + 32) /\ getr R' 10 = zw (ZP + 8)
    /\ (forall q, reg_in q [5; 10; 11; 23]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (S + 12) 4 0 /\ cell s6a_segs M' (FA + 280) 8 (shadow_of (S + 76))
    /\ cell s6a_segs M' (S + 76) 4 0 /\ cell s6a_segs M' (FA + 248) 8 (shadow_of ZP)
    /\ cell s6a_segs M' (NF + 32) 8 NIN /\ cell s6a_segs M' (FA + 112) 8 NF
    /\ cell s6a_segs M' (FA + 104) 8 (shadow_of NF) /\ cell s6a_segs M' (FA + 96) 8 NF
    /\ agree_out [(S + 12, 4); (FA + 280, 8); (S + 76, 4); (FA + 248, 8); (NF + 32, 8); (FA + 112, 8); (FA + 104, 8);
                  (FA + 96, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbEntA2 ()) [] "#3#op%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3g0000g0018S1!s-$[S11g0029S12Q!s%1g002^S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g003CS1;Q10Q11Q15!s\%<O1S1=pB1000S1>g003eQ!t@$4QS1?!t7$!t/&@O1S1AQ1:O2S1Bg0056S1CQ!s%-g005TS1DQ!t=$5nS1Ef5g006oS1FQ1Ag007RS1GQ1?Q!t~%HO1S1Ig0080S1Jg008LS1KQ1AQ1IO2dO3O2g008oS1Lf4O1O3Q!t+$Q1Ef6Q!sz$Q!su&!up$MO1S1NQ1JQ!sk&N!sk&Q1Lf3!sf17!sf-2!si$!uW$OO1S1PO1S1Q!sn-Q!sn-5!sn18!tV12!st'!vT&RO1S1S!s2%T!sx-T!sx,g00:!tk29!tk4!sx,UO1S1VO1S1W!sv-W!tp=:!tp1!sf$XO1S1Y!sf-Y!sf-6!sf1;!sf1!uH$ZO1S1[!sf-[!uF0;?f7O1O1O3g00<QS1\!uA'!s%G?!uk-!s2%SO1S1]!sx$!s$DS1^f;O2Q1\g00<mS1_f<!tL1!s}%V!s[1`!z%$=JS1a!sT'!w7&b!up'?Q!y5%cO1S1dO1S1eO2S1f!s`%gS1gg00>CS1hf<!tO$Q1_f=!tJ1!tD&S1iO1S1jO2Q1fO2S1kQ1gQ1hf=!s_+>!u'4!s/%i!sh'l!u3,m!sn&!sa$^f>O2S1n!sn&?!sn$!~i$o!sM&g00>aS1p!sH$hf?O2Q1gf?Q1aQ!ud0!y<$qO1S1rO1S1sO2S1tO2!sg$?<S1u!t1&CQ1jO2fD!u2+DQ1`O2fCO2O2Q!sM/mO2fE!sM+E!sM8E!st6!s^&!sM/DQ1oO2fG!sM+G!st%D!sM1G!st%!tC0!s^&!sM2mO2fF!sM+F!sM-g00?VS1vfJ!t1$Q!s0%j!s0+m!sI$@gS1wg00B4S1xfOfLQ1jO4Q1wQ1xfPfLQ1mO4g00CHS1yQ1xfQfNg00DJS1zQ!s%7g00DiS1{!xR%|O1S1}O1S1~O1S20O1S21O1S22O1S23fKO5!}g$pQ1\fQg00EHS24Q19f0O2S25!xS$Q25Q1_fQ!u>$!uQ&F2S26!~M$=fTf1O1g00FKS27Q1<O1S28O3O1!#8q$i201xpB1120!t:+Q1_fP!yK$SO1S29O2Q!t;1!sC%6O1S2:!tC%Q!t>+Uf1O1Q!t1/!t+6Q!{p-?Q1H!{^+2;!t;4Q!#3o3@O1S2<!sV%=!s,%>!tU3V!tUM7O1S2?!tF92=O1S2@!t+3W!t+:g00FmS2AfWfTQ1`O3Q2AfXfTQ1j!s2%YfTQ1m!s2%ZfTQ1o!s2%[Q1_g00GoS2BfW!}m1!#4c$2CO2S2!|Q$!#6vL!s%%?!s%@rO1!s$QS2E!s,%FO2S2GQ1W!u:%\Q2G!tk$lO1S2HO3g00HLS2Ig00HfS2Jg00IL!w%%!xm0!tw82!sG1?Q1Z!tgCO1Q1^O2S2KdQ2Kg00J2S2LQ1CQ1_Q2BQ1_fYQ2;O2S2MQ!vi$2!~|$Cg00JPS2NQ1BQ1BQ2NQ1>!s%$pg00JjS2OQ1xfag00L2S2Pp,2fxf_!#;_$M3S2QO1f`g00NGS2RO5Q!sI'1!sI%OZO1f0Q2RO5S2SO4S2T!zB$!#<}&1!#<},@O1Q1JO3S2UO2S2VQ1LQ1_f\!u-&WO1O3S2X!sf<O!sf+YO2S2ZQ1LfZ!s[%[!s[<c!s[+\O2S2]!tC&[Q2?O2S2^!sf%_!sf;2<!sf+`O2S2a!sf&]!t'$5O1S2bO2!sk%c!sk$0Q1AO1S2dQ1Dg00PoS2eg00QOS2ff0g00RVS2gQ2dQ2UQ!s/&`!s/'Y!s/'\g00S6S2hQ2dO1O3!s$&2g00SVS2iO3S2j!u$,3f1O2S2kQ1Efaf1O2O3!#5Z&11q!}w$1S2l!to$yQ1xf0!w@&9O2S2mQ1~Q1hO5S2n!sI2^Q!#=n2M!zQ,S2oO2S2pQ23f2O5!sa/2W!sz,q!szAq!su,rO2S2sQ23g00T6S2tf]O1!t#2^Q23fZO5S2u!s~5jO2S2vQ23f[O5S2w!tHA!}++S2xO2S2yQ23Q2tf[!tC3!sa2!#Cb%S2zO2S2{!t=&!|a%UHS2|Q2gg00VOS2}!#K3$O2S2~g00VoS30!#KI%2m!sy$4O1S31O4!xh$~Q!sE,pQ2b!s=6WQ!sT8s!sT9^!s=9v!s=9y!s=9{!s=&hQ2~O1S32!zN+!s$&f`f0O3Q1:!#9=+af0!#9='!s<,2!#9S,S33!#9V-O2O2S34!#:,$S35!s/%!s$1i222M'pB012!s4$32R!s4%3O2i241z!s3$4Q!#5p,fZ!#5e+S36!uF$!#5c5Q!#4f$!#4+$!#3U$!~s%!~4%!|I%!|+1!{^$!#6}%2W!t4,O5S37!sU$!{_0!{>$!|5$!uR9!uL'!uF'!uA6X!t3$S38!#8'&!uAc!tv<!t?&]!t?&9!v]&:O5S3;!sZ$!}3$!|o1!|N$!uX%4!uX7!u^?g00WOS3<!uZ&!yH'CQ2DQ1hO3S3=O1S3>!s<%fY!#?:$X0S3?Q2DQ2BfY!s_$O2g00XMS3@!s7+!#5a&g00XmS3A!s?&!#L1$!uW&B!u>$\Q1hQ3@!yI&S3C!sL%3C!sp&!sn+YTS3D!yp'1g!ts&2S3E!sn$!s7$3@f[!sn&!#Hv%3F!sL$!sn-Z;S3G!sM&Q3=!ui'Bf\!s`&H!us$!sV,aS3I!sC&!sV,3@!wo&f]!sR'Q39!s@&^!ts&CQ3<f`!s`&!ve'aQ1_Q!v`+a!tC&JO2Q3@!s5&!v^,Q3A!s:&Q!vN2b!s_&K!vN&K!vN0Q3D!sH&Q!v>2c!s^&L!v>&L!v>0Q3G!sH&!v90d!s[&M!v9-Q3I!s>&!v40e!sQ&Nfe!sP+2B!s=+O!sM&f!s6&P!vD&h!vD2i!vD0i!sT&Q!vD%!s5'R!vG1i!vG8j!sS&S!vG&S!vG4j!vG8k!s^&T!vG&T!vG4k!vG5l!s[&U!vG2l!vG5m!s9$fm!vD/!s:%S3V!sJ&n!s]%1Cf5Q2IQ2Jg00[GS3W!|T'!ue$eS3XO1S3Y!un+f0O2S3ZQ1gf0!sN&S3[f=Q!sO%\!sO,8!v4$f8!sL+]fE!sL$!sI,@!sI%@!sI&g00[hS3^Q1bQ2CO2S3_!~5&1bO2S3`!wA&2C!tk$!uS%S3a!s/'b!sF&!sT%cg00\PS3dg00\lS3e!s}%f1O3pB0000i252HapB0125S3fQ3cQ3d!t1'!vK$g!t$%pB1!sI$hQ!tj%1sO2S3iQ!t_+1s!#4/'1t!x6'S3j!s/'k!t&&!tR%1s!tR,!tL'l!tL0!sk,!tI'm!tI'!#@D$PO1S3nO1S3oO2S3p!tY,3o!tY,aQ1b!s7$S3q!td,r!s/'s!td03o!td5t!td0!sk,!td'u!td'eO2S3v!v/-e!tT,f!tI,w!s/'x!v/1e!tI5y!v/1f!tI3zQ!#f~0!|4$gg00]PS3{g00^<S3|g00^hS3}!#MP$_QS3~!sR$!#X?323O1S40O1S41O1S42O1S4!s:$4O1S45O2S46Q!so$Q!sj%44O2S47!s:11O2S48!s:01zQ1{O!s?$9g00`:!tZ%`c!u$$bO2!sN'{O2O3S4:O3S4;!#Bg$g00aLS4<O2S4=Q2gQ3{Q3|!t,345O1S4>O2S4?Q!ub'b8S4@!s1&a!s-%cB!#TP$2S4AQ47O3S4B!u512O2S4C!t-1}O2S4DQ!tf%E!tf%Q!ta%F!ta&!s/,=!s/4!sJ~!sJ&!v/+!wg+!w\220O2S4G!u9$!u4-H!t%=H!s/4!sJ~!sJ3!uF,!x<&Q!wm+!yq22!wv$IQ!w]'!uQ+J!sqT1|O2S4K!vB+!sq+L!uB=!sA+J!sJ=J!sS4!snP=!u?E!v%&!{=$M!xR3N!so'N!sx3!s/,!sJ~!sJ~!sJ_!#3I143O2S4O!y/94!|K$PQ4I!vw0Q!sz'Q!sz3!so0!wb%!t-$R!sd-S!s[4!}q4!sm,RQ!#5e&!sf+T!tL'!yZ5!tg4!zJH!sw+S!s/4T!s/4!}z4!ur6C!u4-!vX1U!tK4!~r=!t#84P!st-V!sk=!sA+U!sJF=!sJ==!sJ~!sJ6hQ3{!#^a,!s$~!s$~!s$dg00c`S4W!v'$g00d@S4X!xo$X!#=c$d^S4YQ1Cf4O2f2g00e<S4ZQ1CO1O4S4[f1!sQ%Q!sL%5O2S4\f3!s5&6O2O4O4g00eZS4]!s]$g00f8S4^g00f\S4_!s;'gGS4`g00gfS4aQ4ag00hFS4bg00hfS4cQ!sQ&Q4`Q!sG$Q!sB$iJS4d!sB;nS4e!u>%jYS4fQ1C!#Sx$4gg00k<S4hg00kcS4i!sA$UO2S4j!t~$lFS4kO7Q!t&9Q!s}$Q4jg00lfS4lg00mMS4m!s<$!t6%bO2S4nQ11Q1!#nq&O3S4oO4Q4kO7O7Q27Q4aO1Q4^!t29^!uM:n0S4p!sY9!t|@og00nTS4qQ4g!tT'6S4r!tW,!se@!vB%@O2S4sQ4qg00o;S4t!v~%o^S4u!t4%!sP'3O2S4vO3S4wQ4jO3!tA'8!uoBg010AS4x!uXVt!tw-4O2S4y!wT'mO2S4zO3S4{Q4hQ4s!t\&!swHs!sl'oO2S4|O3S4}!sl$y!x;M!uEc?!#G{'~!t\'jO2S50O3S51!uJO!u1%~!u1~!t3+!u1%!$,=%2S52!w<N52!u^'`O2S53O3S54!u^0!u1y!vk&y!tyI{!vk~!vk+!t3$!v[J!vB&y!vB~!vB'!t`+S55!tcH!vEN!ysF!#6k$!#6`$dO1O3S56!vA'!t,`!z4%^O2S57!z/0S58!t$a!x7%!tth!wI&!sri4!srn7!zk1!sr+c!vNVg!wE$v!wE+9!sVBvQ4l!y/03nO1!#9p'S5:O7O8!s$=g010e!t-,bO2S5;g011Gf0f2Q2IQ2eg0129S5<O2S5=Q1D!s9&Yf0f2O2Q5<O3dg013E!y[$hf!tM$S5>i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#o\$:i2;4__x3!s4$;i2<4__x4!s4$<i2=4__x5!s4$=i2>4__x6!s4$>!t`$!s%2!#dQ&!$1_$f5!#dt&5?Q3=g013dS5@!#_5%5A!#iQ%6!#iQ'f2O2f7!#i;,!$8{'5!$8{$6O!$8{&6!$8{$5O!$9J/5!$9q$7!sM+7!sM88!s<+!s^,`O2f8!sM17!st%8!sM+8!tT%7!sM19!s<+!s^,`O2f9!sM4!st4!sM-!s9$<Q!$>p'!s8$^!$@+,=Q!$?[,k!s;,`!s;+n!wG,>O!wG$>Q3q!#kj+!s+t129!s+$:!s+$;!s+$<!s+$=!s+$>f0fJfyfzf{f|fKf9fPfbfcfdfefffgfifjfkfmfofpODi2?7__arith!zs$?i2@7__sat25!s7$@i2A!s7&6!s7$Ai2B!s7&7!s7$Bi2C!s7&8!s7$Ci2D!s7&9!s7$Di2E!s7%30!s7$Ei2F!s7&1!s7$Fi2G!s7&2!s7$Gi2H2H!sT%Hi2I2H!t]%Ii2J3H1!s\%Ji2K2r!s2%Ki2L2q!s2%Li2M3H1!t\%Mi2N3H1!u3%Ni2O3H1!t2%O!sk'P3H1!t9%Pi2Q2r!s2%Qi2R2q!s2%Ri2S2H!sw%Si2T2H!ur%Ti2U2H!t&%U!to'V2H4!s2$Vi2W1r!s1$W!s+$1i2X2H3!s2$Xi2Y2H!tX%Yi2Z2H!u3%Z!s+$Hi2[1H!s1$[!#sO,!#p7$Q38!yy&g014AS5BQ10f0O1Q10f1!#pD%DQ10f2O1f1!$'$$!#r{$4f3f2O2!s/%1O2O3S5C!~V'!sI'2f1!sI%2f0O2!sc&0f3O1!sA$!#3-%S5DQ5C!sB&4O1!t$$!#zP'14_f2!tJ%f0n20010!s#$12!s-%0i2\2b!#5d$\i2]2b!#5~$]i2^1n!s1$^S5EQ!uR45D!{L$\!s+$]!s+$^S5Ff0Q1!$P]$9!$<60!$<&4!s%2!sD$!$Ap$!s$/S5G!s93O1S5H!$7z$5IQ1LQ5HO1S5JQ2IQ1CQ5HO2!vc+Q19Q5I!ve$!s1$JO2O3dO!y/%[S5K!sP$!$Qj$9Q!s}$Q1K!s2%O2dO3Q5!t6$Lg015CS5MQ1:Q5IQ1:!$+%9OQ1xfc!$<T'af2fbQ!$<g3!$?J3!$Tz,!ug9NO1S5O!$=@%O4!yr':Q!$<u'^!$<u$5P!$SV$!sF+ZQ1Lf\!s;2!$<5&]!$<5$5Q!sF2!$;m&_Q!$;e&!uT$dQ!$:S'!$:J$c!$:J-!$:E$!sl$!$6v-29O2S5R!$9F&!sF2`Q2oO2S5S!$1C+5P!#{1$!$1C$!sV/5P!sl=rO2S5T!$/b+_!#xa$5U!$/b$5V!sq2QQ23f\!sp6!#Ot$WQ23f]!t77xO2S5XQ23Q3:!sF7zO2S5Y!se-2|Q!$7815R!$8S75S!$7f75P!sT9T!sT9Q!s=9W!s=9X!s=9Y!s=%!$8y5b!$8y3c!$8y-!$8c4O!$3QKi2_1b!s3$_Q5EQ!#3U05N!~R&ZQ5O!~J'N!~J3Z!~J,O!~J2[!~J1N!~J-!$`H$Q5OO3S5\Q!~E&Z!~EBd!~2+bQ5Ifc!~F2f2!}e?_!}e&]!}e7]!}e:^!}e&^!}e:`!}eBd!}eD_!}e&_!|w:a!}e&`!}e-]!}e<]!sl=!}e$a!}e,`!sk,S5b!sn2^!}C9a!}b&cQ23f^!t47!}b$d!t4,^!t4/e!sX7!}t$f!sw-!}t6_!}F9`!|Y9]!sT9a!sT9!$Cw85c!s=9d!s=9f!}t<c!}t4d!}tk!}o%g015_S5gg016@S5hg017HS5iQ1xf`g018NS5jf_g019RS5kQ1CQ2gQ1Cf^!s-&\!s-&]!s-&[!s-%!x/&[!x//l!sI&ZQ2hQ1C!#nC0g019oS5m!s0$;6S5ng01<9S5oO4S5pO3S5qg01==S5rg01>ES5sg01?KS5tg01@SS5ug01A[S5vQ!$^r9!s%B4>O1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:g01BcS6;Q2;O1O2S6<!$6E$6=Q2FQ!$ZB$!$X`%6>O3S6?Q5sQ5vQ!sk%@Q2zQ!$ZQ5H!#?b/6AO3S6BO2S6!wr$5hQ5rQ!sq%6:Q29Q2!t&$DO2S6E!sH%g01CkS6FQ!tX&!$/y$Q6;Q1hO1O4S6G!sO+E3Q5<g01F;!sF'!sN/H!tA,5sQ5tQ!wT%!uw%IO1S6J!uj&KQ2FQ!u]%LQ!t~%M!t~-LQ!tp%N!s:&6FQ!sY%!tk6O!sJ'!tL16JQ1hQ2bO3S6P!t1&Q!t1-P!t1&R!t1-!sY%3Q!y[/!u-%SO1S6TO1S6UO1S6VO4S6WQ2hQ5hO1O3S6XO3S6YO3S6ZO3S6[O3S6\O3S6]O3S6^O3S6_O3S6`O3S6ag01FmS6bf\Q1mf^Q1`Q2WQ2{!#9-$6AO2S6cfAfC!}%$!#w[$Q!#t^%!#sk%!yY$dQ!#se%!#\WXvQ4h!#k6&v!#a8%2;O2S6eO3S6f!#\0&6g!soA6fQ4l!so-zO3S6h!#c}+5;Q5>pB21!#Ro%!#Op$8!#[+$Q1!#Z/%!#7}$0!tP&iO2S6jQ1gQ6i!s>%1mO2S6k!#4}$1129f0f]O!#Oi$?S6l!vJ7!v@/!v%UzO2S6mO3S6n!v%+o!uDF!uA,!sh$pO2S6q!u&+_!u&,r!u&`!t|1!yL%sO3S6t!uC053O3S6u!#by&!u5F!u3%6AO2!w@&`O2S6v!w>-!u:-wO<!#\''g01HHS6xQ5pQ6=O2S6yQ6>O2S6zQ1_Q!s?&@O2S6{!v;&|!#\#&Q6{!u:&}!s4$y!#9/$6~O2O2eQ!#:4%!sg$CO4eQ5!~%%qQ6EQ6`Q!|['\Q1m!|[$mQ!$_\$>O2S70fAfAQ!y:w9O2S71O3S7!#m-'73!y:P!sh$4O2S75!{>676!y:n!v'%7O3S78Q4hQ!}[+!y+M2>O2Q6k!}:879!xz+!x_0:O2S7:!u`&;!x_+7:!t_&<Q!xT7E!xT1GQ6_g01ILS7=!sK$!xY'f?!v@C^!#kKXl!#kK,7>!#lB'59O8!vNAS7!ta$!$}N$0O2S7@!#cv%1O2S7A!#bw-S7Bf0f]fOO!#]o$?!#8>4!$,O$!x_J!u-%z!xFB!$Iu&mO2f!#`>$!vcw6h!#pp/S7C!$&SH!s^%!#uA/!#@{$XO1O1S7DO!}#$E!#9X&8!z}H6k!%&0$7F!{3&1!#9I$7G!$u~+!t%$2S7H!$L@/!{L$fN!wh+6lO:Q2NQ4W!${O$7IQ7I!#OI&;Q7IO1S7Jg01JaS7KQ1xf!#O[%!{w$jf`Q!#Gs-_!#Gk1!#H'1Q1_Q3H!#5c$7LQ!#H7'!#Gl4Q5mO3Q5nQ5oO4S7MQ6=!#OQ&1!#Ap&O4g01KaQ7I!zW%N!#co&g01LCS7Of0O1Q6xQ7M!#BC'2O3S7PO2i2`2bs!vr$`!}c3G!}c1HQ6^!#UN%1hO2S7Q!#UQ%!~p&!t$'S7RQ7RO3!ss1HO4eS7S!sv-MQ6]Q6bf]Q1jf^Q1`f]Q2{Q6cfB!#A[8!#AQh!~],T!#w&G!#<a'0O3S7U!#A8T!w[%V!$Z_$!#<j$jO2S7W!#A+/^!#6p+XQ6rQ!#<r/!w%'KO2S7Y!#<m$7ZQ!#<W&!#<L$7Y!yg&[!#6v4M!x91NQ6\!wA+\Q1mf]Q2mQ70fBfAQ7XQ76Q!#8G,7ZQ!#81&7<Q!t-7N!t-1OQ6[Q!#7y&!t3$]f@Q7?Q7Bf0f^fQ!#5on50!#5oIj!#5o~Q7U!#5o1\!#5oH!s^%!#5OR7W!#5O%]!#5O+!yl$^Q!#5?5^fP!w8+7X!#5?$!#57-7JQ!#5&37M!z-$!#3r3Q7NO3Q7P!#Vo%!#3<3O!#3<3ZQ!~V0QQ6Y!$qM$f]!uD$!#zD&^Q2bO2S7_Q!#^G$zO!#z<+_Q6AO!#q?$!$r8&3_Q3bQ3fQ3hQ3iQ3kQ3lQ3mQ3pQ3sQ3tQ3ug01M@S7`!$k$&7a!#=J%!t6$bQ3g!s6%Q3MO!#zG/S7cQ3vQ3xQ3yQ3zQ7`!$jV&7!$^`%fdO2!sf,2B!$i|&7e!sp3fQ7`fg!sD&!sW&fg!sd/3Q!sZ3h!v7$!#P65!$E8,2O2S7if!|B+O4S7j!{%Dx!{@\!#G2+k!sVA!$5:%!#6g+l!$/d-!$>=\!#Fp'!x+$mO3S7n!#I5+52Q6!s:$!$E-&!szG52Q6sO3!t~0!}:E!s+$:!wi&!#5y%W!#D6$p!}E,`O2S7q!#8L$rO!$&l,1!u8&sQ1_f2!#MJ$7t!{Q+2!#MI$7uf1O2!~%1!s+$:f0fjfifUO!#|1$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gi2a!$#L%!sg%ai2b!s7&!#ks$bi2c!s7&!$#V$cQ!%1%$hO2S7vg01N1S7wf]O1O6!#:C3JO2S7x!uZ&y!#:C2x!sl&z!#9;4Q!#3@0RQ6X!#3-4!~|%]Q2!$-:-]Q2>!~|UQ7aQ!~F3dQ7fQ7gQ!}8<!|q\!|DC!$Cr+z!zO2S7{!|Ob!|627!$8X+!tbJ77!|3d!|%%7G!{w%|!{w+!{m+9O2S7}!{m-!#PW$~!{m>hfifS!{m[!{b%!{W%!{L&7vQ!{=27y!#A1/!zt6R!zt1!#ax'!zy/!#<]:bQ1L!%1H$3!#<G&!#Gy$!#I&$f\O3!#<U+!{?%g01NR!#B7&23fZfZf>!t:&Z!w1$DQ1Cf[f0O!$;]$4Q!#Xnaq!xd,!#@%E!tL$0!tL%!#?d%[!#FY&!%+J$!$u|%?Q2bg01O\S80!$rl$81O2S82O2S83O2g01P<fZQ83g01P_S8!#wl$\Q1hfZO2S85Q1g!sF$O2S86O2Q1pQ!s;'!t2-!#47$87O2S88O2S89!t&$QJS8:Q85Q86!s+$9g01R3!s1$5Q2Ip-0Q85O2O3g01RYS8;!{0'g!uW$!uh$0!s4%!#N$$S>S8<Q1gf1f0O2O1i2d1y!sM$d!sS%S8=fZfZ!#MY$fZO2Q83Q88g01S\S8!$?z7a!t:0!s19a!sS&!s}$g01TBS8?!td+TeS8@Q1a!td&4O2i2e1m!sc$e!s+$!$yF$b!#O@&bO2Q82Q87Q!ta83?!taE3?!ta/Q!t\'Q8@Q3?!tW,!tR0!wn$!sW&!ww%AQ81!y9%UIS8Bg01UnS8!tY-80Q8!tQ;8!tK+0f0O1!t;&0S8DQ23Q2bQ8AO<S8EOBOBO<O!#_vC!#889!#Q<8!$HkT1r!$Hk-8F!$JLD!t2S9O3S8G!#7cK!w%$pQ!%,M&1tO2S8H!|r%7A!{L$!#YW&oO2S8I!#7I2f0f[fK!#K;&O4O3O6O8!#6_/!#KJIJO2!%0|$!#5|:!sO'VO2!#6,-!#7L0WO4eg01VMS8J!#7Q$O2O6!s$7g01VnS8K!sb+!#sR%CQ6aO3O4S8LeQ8Lg01X5!sp$!t4$aQ7MO3!sR'W!s/'!#t8'Q!#u$2!#u:+!#ug'M!sJ4!#wK%Q!#w}&Q6C!#9U&!$#>0!s$'S8Mf0O4Q!u5%aQ7MQ8MO4S8NeQ8Ng01YCS8O!$,j%1Efa!%N$&IQ1JO3O2S8PQ1Lf`!$-_0!sP/N!sP+QQ1Lf!%O#$8R!sS9Q!sS+SQ1Lf_!sS%T!sS9T!sS+UQ1LQ2F!sT%V!sT9W!sT+W!$1%'S8X!sS9Y!sS+Y!sS-Z!sS9[!sS+[Q1LQ3:!sT%\Q3dO2S8]O2S8^O2S8_O2S8`O2S8aO2f[Q8OQ8RQ8afZ!s1$TQ8`fY!s1$VQ8_fX!s1$XQ8^fW!s1$ZQ8]fV!s1$\Q3dfUQ1JO4!s$/!to,!w^$!#bJ%a!#bJ/`Q!#bB0!#bZ1Q3:Q!#b['!#b?B8bQ6@!$40+!tI&Q!tI&8bQ6:!sD4S!sD-J!sD4U!sD-;!xB$S8c!sL4W!sL,5vQ6SO1S8dO2O1S8e!sO0YQ!s72[!s`1TO1S8f!t-&3dO!$/X/S8geQ8geg01Y^Q8bfaQ2gQ2}!#;q$ZfS8hO2S8i!$1@%8hQ1IQ6@!$1W$!s=0NQ6:!s=6QQ6J!s=6TQ8c!s=6WQ8d!s=6Y!s=9[Q8fO4Q2hQ8i!~]3S8jO3S8keQ8kQ8OQ!#A_'aO2S8lQ1gfa!#[v$8m!#7k$!sH+!{&$nQ1gf_!sH&oO2S8p!sK0!{J$qQ1gf`!sK&rO2S8s!sK0!{y$tQ1gf^!sK&uO2S8v!sK/Q5eO2S8wQ1gQ5e!%bj0PO1S8xO1O2S8yO2S8zO2S8{!t20!}2$|Q1gf]!#:3%}O2S8~!}Q%90O2S91O2S92O2S93O2!|k$lQ8mQ!#a$t!$dB%!#Ne'94!#sVN95Q1!#w%$^f!u-$6Q!#sL197f0fbfV!#`I'!#r+uu!#c;098!#c;H!#?E$!s^-9!#qgJv!y2%9:!#?'%!s3$;!#>y1bfU!#>y+!x1$pQ93!s/$nQ8o!#gp'`fR!v;a!#tl,!u9I7FQ!t|4`!#iF+!t|&sQ9!z8%qQ8r!t|+afT!t|b\!t|S]!t|5afS!t|2vQ91!s/$tQ8uQ95Q!z7$_!#gZ,!z7u!#`a+|O3S9<!zE2=!u_R!#V1$0!#Ed$9>!ym&?!ut5_!#}'+!ut&{Q90!s/$wQ8zp-0Q!#J%pg01[nS9@!sE7f3O6S9AO7S9B!}-JgQ!$--5FO2S9CO3S9D!v`+E!vUCi2f4__p!$[v$f!uo&1pQ3Zf1O2S9!#|@$h!#c7%!t1$G!#Y}5ff0Q1gQ5UQ3qO2Q5Uf6!#Z/'!vkr9AQ5:!#M1-!vH?9D!#M{28x!#M{,!#]TG!v4,f1!#Lw$!$af$Q1gQ9GQ8y!v-;!#;1$U!v-2!z/&~Q3d!s/$|Q8}!vB\!yH-!#9cD!uD09F!#9_1!x6-f^Q1tO2f^fN!x4~!#R?/8F!wRU!#QA$gf1!%T#2!uB,8t!u;/O4!#H%1!#?<-g01\RS9HQ5jfb!#H%/a!#Gy1!#H91Q5e!#H:+!#H%B9IQ68O2S9J!yW&JQ1f!yd%!#AV,9HQ9IQ69O2S9!%`]%9K!sO>IO2S9!%{?%9L!sO>SO2S9M!sO&M!sO>TO2S9N!sO&N!{K$!sO9UO2S9O!sO&O!wP$O2!#HB1S9PeQ9Peg01]VQ9I!#H>%8CQ1CO2S9QQ30!s4%Q68Q1f!#Fv$!s=09!s=9I!s=9S!s=9TQ8y!s=6UQ1t!#Gz$9QO1S9R!#G{/9!vR$TeQ9TQ1JQ3deQ3deg01^_Q5jfc!yA0b!y92!yQ2Q5V!yR,!yABQ9RO2S9UeQ9UQ8Og01_hS9VQ1xfeQ5jfd!tG0c!t?2!tW2Q5b!tX,!zbDWQ30g01a0S9XQ2eQ6DQ2iO4S9YO4S9ZQ1pQ!tW'!sR$Q!sM&B!sM&[O4S9\!sM<?!sM&]O4S9^!sM<L!sM&_O4S9`!sM<P!sM&aO4S9b!sM;5sQ8dQ2?Q2@O3S9c!s[&dO4S9e!s[>!$Ry%:O3S9fQ5<O4S9gO4S9h!s[?@Q2oQ6AO3S9i!s[&jO4S9k!t8B;!$T3$9l!s[&mO4S9n!t8Br!$US,8O1O1S9oO1S9pO3S9q!sp&rO4S9s!sp;9c!sM&tO4S9u!t?A1j!t?&7D!t<%vO3S9w!sh&xO4S9y!u%BxQ1jO3S9z!s[&{O4S9|!s[BzQ2xO3S9}!s[&~O4S:0!#OZ$:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<!#P&$!#@r'a!#t/$:=O2S:>!#E#%a!$FY$8IO2S:!#I'Z>!#CaN!$JP+:@!#PQC:AQ1CQ!$Dw&!#C0%!u<$B!#;\0S:Cf0fbfTO2S:!#ua$?S:EQ!#MJb!#yk@8Q4hQ!#hC'S:F!#MwI1!$%\&>O2S:G!wE$!#P/3SO2S:H!#=t+!#:;&!#g_$9W!$K$$:I!v/&JO2S:K!t%%Q:I!xF/LO2eg01b6S:M!s_$DO2eQ2ep-0g01c;S:N!|;'YO3g01cXS:O!zk'g01d\S:P!sI-S:QO4Q!ss%:QO2n!$}L&20101eQ9ZeQ8OQ9\Q:<!zB0c!$+:$:RO2S:S!u~&c!$S{$!tz%T!wyY!#W@,!zBF!$X$+:U!zBEVQ1CQ96!zB0!u<$W!zB3Xf0fdfXO2S:Y!zB'Z!uGZ!#WNI!$XE$!zB-[!zBG9:!zB+!wB+!z?2dfWO2S:\!z??@O2S:]!v+&^O2S:_!z?']!xC/`O2e!yE&6B!z:+Q!z5,[O3Q!z0,Q!z',[O3S:a!z',a!z'6\!z'%^Q:;!z'/!&?[%a!$_A$:!$;#%:c!$=F$!$T=&:cQ6!|8'!$/yG!$;;0Q1_fi!t0&!%~^%!tN%:!$;D1Q1_fk!sO&!%~]%:!%sH-000Q7`!%}l&!s\$fi!$</1!%};%:g!s^1f3!%{u$Q!%{p$1b!#E}$`eS:hO1S:iQ3wf6Q!s3%jQ3rf9!s3&kQ3jf<!s3&lQ3!#|X'!zm2!%[-,Q7if2!$<?+!$<K-!#MEC!#Y<V!#Ue-yQ6e!$1N+!|,+!s}]o!sr359O8S:mO8!t+dl!%O},!#[0'EO8!$2sP!#3x,!yP$nO2S:o!y'+f2O2S:p!xu%S:q!y^&!$Yy$!{J'h!$32%!{\$!yN/!#P^,:f0fp!zd&p!t:&r!z+&sf6fb!%$3%!$3I$!$2k$!$2}$!$37$!$3I$!$3aYg01e9S:tQ:bQ!#=Fc!#@1D!%J{[!$m1+:u!#7;Af!#`|/!%Jh$!#>XHg!$^o&:v!#6p-f2!w\&wO2S:xQ1\Q:w!#RB%!xB5!#>~$fTO3S:y!t4$?O2!#7i8=O2S:z!#5j1z!#5j+!#7`,?!#7`6]!#7`:]O3S:{!#7`+{!#7`5^!#7`$`Q::!#7`1!$KV&:|!#`$$:!$;='Q:|!#7X_!&6;&!|O%h!#6a1!&5V%:~!#7A4k!s^/k!$Kd/V!sT2:iQ3wQ:jQ3rQ:kQ3jQ!#6\-!#6_<!#6H$!%jF13O2S;0!#6s-!#6i~!%Yo'!|?+!#5eF5!#6/g~!#6/8!#61H!s+$!$9z'CQ7AQ!#5g+\Q1^f3!#Zh$1h!s0%!|h'3!#5q8!#5w1!s+$;f0fofqQ2Bfq!y?%;1f5f`fdO!tf%!#5vwQ:tf!#5pZ\!#5pd!$6GF!#5CV]Q!#59$:pQ1\f2!#4{>cfUfV!#cp'!#4x9KO2S;2!#4x0;2!#4x7L!#4x6_!#4x:_O3S;3!#4x';3!#4x5`!#4x$bQ:9!$EA%!wx$!$8p%!#LU%2b!tY+!u~$4Q8OQ7!&=y$_fb!sF,!#vO'c!#{bb!$_JKn!#Je/!x/J!$Kc$!#J[5c!#z}/!uS$1hO2Q7wfb!$JZ$!x-5JO2S;4!$:h$!x-+4!vS/!x-+P!x-7a!x-;aO3S;5!x-,5!x-6b!x-%eQ:8!#Qg/`!%?v$;6O2S;7!wp&`Q2@!#LJ&;8Q!#Qg~!#Qg%!#uf2!tb$9O3S;:!#?z&;;!#R$C;<Q!#R$4!sq$=!#R$1;>f0fa!$#b+S;!z>Z!#{-,!u]A!uW2@O2S;@O3S;A!#R>0;B!#R>G?!wq&1!sq&C!zd7afQO2S;D!zg,!zT48dO2S;E!vE&!&t}'Q;E!xr,O2S;G!zZ'9c!zZ7d!zZ;dO3S;H!zZ,H!zZ6e!zZ%hQ:7!zZ$pQ!#`M-:!tT+!u5&!#fR$2S;IQ!%hA&fNS;J!tL%1LQ:=O1Q1~O4Q5<O3S;KO2Q!#HF~!#HF?:@!y/Q!uP$LO3S;M!#4`0!#H2L!#H$-!$YE0!vj,!#9}4Q!#Gp&Q8OQ;IQ;K!#CL4!$qQN71Q4hQ;L!#A&&!u0:Q;I!$qI&g01gNS;N!x7%:=Q1~Q!#ci~!wE,7!%|N&31O2S;OO3S;P!#9#OS;QQ!#d&,Q:B!sr&R!}O4S;SQ!#c~&Q84g01h]S;T!%@T'1~!wy&GQ13O1!sn&UQ8;!#uK%;TQ80Q1\g01i7S;V!s`,!sX&!$Tw%G!&#R&;WQ1~Q3!s?'!sw%XO<!xOa!%xj%!t4,Y!x_$O!x_DU!x_'S;ZO4S;[Q!&{}-b!#fn$;\!&{x0Q;\!ul$~O1S;]O2O2O2fCf1g01iYS;^!sg,c!sg&_!%VE$f!tj$`O2S;aQ1gQ;`!st$_Q;]O2S;bO2S;c!#3c$!sG231!t5%S;dQ8:Q;aQ;c!sJ3!$XC-1O1S;eO2S;fO2Q8<Q;aO1Q!$[~<8=Q;`Q;`!w]&!tr%gQ;bQ;f!$Yr81!t?0!s1:_!sS&!$Yr41_!$Yr8S;h!v/$_!tX'_O2Q;]Q;eQ8BQ!$YhKD!y|&;XO<S;i!$YN$f0O4Q;d!tb'!z/2!$jjE!#WuU72Q!$t]/;j!sVA52Q4lQ;P!#6i'S;k!#7~B!szJM!#7e,!#^WN!{3$74f1O!$/M&_Q74!}q&l!zT%m!sM&:Bf!s6$nQ1gf2!#>T%!'/a%!#OO4f0!{~&3O2S;ofef1O3S;!%|i$?i2g3Hx!}V%gO2i2h2Hx!ti$h!xU%O8!$0K,!#qF/!#=?0!#=4&Q!#=/-JO1g01j@S;qg01j`S;rQ2!%>A$O1!#=F%!#G/%!#?3+9fO4!#?X4g!#?X:gO3S;s!#?X+s!#?X5h!#?X$kQ:6Q!$MC,!#3D%oO2S;tO2Q:T!#?[+o!$w:$;u!uM5;t!$]0&!#?V$v!#?VZ9!#VdC!#G|-!&+s\!#?Y1!uf$wO3S;x!|@+yQ:[!#?YJ!#p{%^!#6h$zQ!#`e1!t,${!#:r$7u!#?f;!#qI$fXO3S;|!#;d&OQ;uQ;v!#:G`;wQ4hQ6s!#:7Cu!#:7&Q!#?k&;tQ23Q!#Lob;y!#>}D}Q!#L%4!vX$~!#>|1<0Q!#v{&!y|e!#AQD;xQ7mO3S<1!#AFP<2!y1-_Q;~!$lC$<3!#AF4<4Q!#w,&Q84Q!#AA,23!#AA0!si%5!#AA4Q!#A<5;W!$lX,!yXbYQ4hQ7m!yXC<5!#@i'<6O4S<7!#@i/d!xA%<8!#@i1<8Q8!#?R%fDf1Q!#@\-e!sZ&9!#>^$<:!#?e+<9!s]$S<;O2S<<!#4Z$!sG22b!#@R%<=Q8:Q<:Q<<!sJ3!#=Z,2bO1S<>O2S<?!#@R$<:!#@RH;gQ<;Q<?!#@G_;hQ<9!u,$IQ1CQ<9O2Q81Q<>Q8E!#?5,<=Q!#?5~!#?52;xQ!&DbM2Q4lQ<1!#?2+<@!#7Z`v!tLT!%Zu'O7S<A!#?_U!%U&$!z6$B!#?i/<B!}:&C!yk%D!sW%f1!#w4$gf2Q7q!sA%E!#?a7;ofgf1O3S<!#g/$!#gw$g!#Ef%!#?J6!#5g&Q:]!ta&GO2Q:`!#?M%!#<~5<GO1Q;qQ;rQ6A!sZ$!#?C=i!#?C6j!#?C:jO3S<!#Wu+<!#Wu6k!#?C$nQ:5!#?C/:bO2Q:?!#?9+;!$56$<!#A`6b!#Wi/<JO!#Wi~!#WiBuQ:F!#V~S!#wk$7~!#VoH<IQ<J!#7K`6eQ4hQ77!#7KCI!#=}3:bQ1~!w#Z!v],:u!#;\DK!vB$@Q:o!#;I0LQ!$=+&Q!#X>~!#X>%6fQ;OO3S<M!#=kQNQ!#X3/n!#KW$<O!#=k5P!#X3+!#U84;O2S<Q!#;M2QQ!#U0'B!#;M1c!sZ&R!#;M%S!#:`,R!#Ty$<TO2S<U!#;M%!sG1!#Ty'<VQ8:Q<SQ<U!sJ3;eO2S<W!#;=%S!#;=LTQ<W!#;=cRQ<R!#;=&R!#T,'!#SL/<VQ!#;=~!#;=2!$'k%!#SL'<X!#;@G!#RP+S<Y!#3aB!szI78!#SL^6i!#:a/6i!zs&Z!y#%!&C]&:nf!s6$\!#:e$:GO!#SE7Q!#S0&!s+$!#:WHI!z{&]O2Q:L!z_&!#8D5<]!#:W'2>!sZ$!#:W=l!#:W6m!#:W:mO3S<^!#:W+^!#:W5n!#:W$sQ:4!#Rt5rO2S<_!#H^%_fcQ9p!#k`3r!s;$S<`!uR6_!#S'/<a!#S'~!#S'u!uu$bO3S<c!{w+d!#6jF!si+!v9%e!%G,$!#lFS9:Q!#Sa4!tc$!&S5&_f2!wZ/!#<_5!#S^-<`Q<a!#<_`<bQ4hQ<e!#<_C`!#<_3<_!#S^f<d!#:PDgQ!#S^4!vU$h!#:O2i!#S^~!#S^3<c!#S^%j!#<qQkQ!#S^-<h!#H_%l!#<q5m!#S^+!#Q@4!u{$n!#<q2n!#Q@?!sZ$o!#<q%p!#<+,o!#Q@%qO2S<r!#58%!sG1!#Q@+sQ8:Q<pQ<r!sJ3!#Q0$t!#<q%p!#<qLqQ<t!#<qco!tu$!#<q$o!#Q09sQ!#<q~!#<q2<c!#Q0Tj!#<n,u!|9,!#Om\!xc$v!#Om0v!z4&w!x@%xQ!#OU6Q!#OJX!t>$y!#5'&Q:]!#9`2!#9U7y!#<%'9p!sj$!#<%=q!#<%6r!#<%:rO3S<z!#<%+z!#<%5s!#<%$uQ:3!#<%%;7Q;8!#;`+?!$'-$<{!#ge56!#;`0|!#;`[=!#;`d;;Q;B!#:2K?!#:25?O2S<!$#\/@!#:2=!$,|$fR!$:[&Q8OQ<{Q<|!#`?a9Q4hQ;@!#:9C{!#:93;6Q23Q!$2-~!$2-+;:!#8S%~!#8SP=!$}]$!$1{%Q;=!}E%=1!#8S4=2Q!$1w&!#8S2a!ws%=3!#8S1=3!#8S+A!#8S1b!sZ&4!#8S$=5!#7f+=4!#8S$=6O2S=7!{b%!sG2!#8S'=8Q8:Q=5Q=7!sJ3<>O2S=9!#8S$=5!#8SK=6Q=9!#8Sb=4!tu$IQ1CQ=4!#8S8=8Q!#8S~!#8S2;:!#NF0=:!#8VG!&~_+S=;!~UC!szI;A!#NF^!#9D$!yT$<!#9D/=<!z}&=!y1%>!sW&;=f!s6$?!#NP$;CO!#zo:;ofd!&j/$!#9eD;GQ1pQ!#7/7F!#N=+@!tx$!#9:=c!#9:6t!#9::tO3S=@!#9:'=@!#9:5u!#9:$yQ:2!#N=41jO2S=A!#N=-v!#N=21j!s;$S=B!uR5=A!#9[/=C!#N=~!#N=e!&/M'S=D!#M|P!ux$E!#M|m!wA%F!#M|-v!#M|J=BQ=C!#:i`50Q4hQ=E!#:iB=B!#:i3=A!#M|f=D!#:-DGQ!#M|-7^!#9{2H!#Mr~!#Mr37U!#<E$=I!#<EQJQ!#Mr-7!&+}%=K!#<E5L!#Mr=!yH%M!#<E2M!#Mr>!sZ%N!#<E%O!#;X,N!#<E%PO2S=Q!#<E%!sG1!#<E+RQ8:Q=OQ=Q!sJ3!#<E$S!#<E%O!#<ELPQ=S!#<EcN!tu$!#<E$N!#<E9RQ!#<Eq!&,=C2Q4lQ=I!#;p,T!#MH]7p!$6i+W!yQ&U!w]%V!#M7m!y@%W!#M7/!#8Z0!#8O7W!#M7+v!sj$!#:{=w!#:{6x!#:{:xO3S=X!#:{+X!#:{5y!#:{$|Q:1!#b:5xO2S=Y!uH%=A!#b31x!uh&Z!uK6Y!#:t0[O!#b3~!#b3t!un$\O3S=]!#;5'^!soA!&5a$!#auh!tM$!#fQ%=F!#:pIZQ=[!#:p`=\Q4h!&AkE=Z!#:p4Y!#:pg^!#8YD`Q!#an4!vN$a!#8X2b!#:z~!#:z3=]!#:z%c!#:zQdQ!#:z-=a!#4O%e!#:z5f!#an>!u{$g!#:z2g!#an?!sZ$h!#:z%i!#:5,h!#:z%!~?$k!#4l%!sG1!#:z+lQ8:Q=iQ=k!sJ3!#:z$m!#:z%i!#:zLjQ=m!#:zc!s%$!#:z%h!#:z9lQ1!#PA~!#PA1=]!#anS=c!#;L,n!#anf!xc$o!#OP0!#g,$S=p!x@%q!#ann!t>$r!#4|%W!#;U-!#906r!#;U'1j!sb$!#;U=z!#;U6{!#;U:{O3S=!$J_+=!$J_6|eQ8OQ:0!%Zg%1pQ!%=D$=Y!#;C1z!uN&t!$2B5R!#;C0u!#;C~!#;CB:U!zPG!#:Ub!&Ez&=_!#:KItQ=u!#:K`6mQ4hQ=\!#:KCt!#:K3:RQ23Q!%@/~Q!$1H+n!#8e%v!#8eQwQ!#8e-:!#F6&x!#8e5y!#8e>zO2S=z!#8e2z!#8e?!sZ${!#8e%|!#7x,{!#8e%}O2S=~!}|&!sG1!#8e'>0Q8:Q=|Q=~!sJ3<>O2S>1!#8e%|!#8eL}Q>1!#8ec{!tu$!#8e${!#8e8>0Q!#8e~!#8e26n!#8eT!&H=+S>2!#8e`6p!$0W0p!z&%>3!x6%4!#8[a!%GB$=r!#8H-!#656^!#`t+x!&[%$!#8H<}!#8H6~!#8H:~O3S>!$|7+>!$|75:0e!&0q3!s$1g01k=!t'+!%ct$!t-$O2S>6Q9YQ2gQ>6Q9[!s/']!s/'_!s/'a!s/'d!s/'g!s/'j!s/'m!s/'r!s/'t!s/'x!s/'{!s/'~Q2hQ>6O!'};?S>7O4S>8eQ>8Q5!u/$2}Q8hQ1CO2S>9Q8!s-$:Q>:Q2}Q!s7$p-0f0!sM+p-0f1g01lFS>;flQ30Q1:Q8CQ!&oN-j!%cC/i!s-&g!s-&h!s-&f!s-%Q1_Q7eQ2FO2!s?&eQ!%cKBf1!&Tx%1f!&F-%i1si2j1kn200112d00012112i12ji2k1a!s?&k!s?'d12^!za$kS><Q30!uc%Q30!u^%!%aQ$O4Q1~O4S>=!w,$:!sN7@Q2oO4Q23O4S>>!sN==Q2FO4!&dR+S>?!sS=:Q2;!tK+@!tK@r!tK+A!sN=K!tK4B!sS=JQ1h!s{+C!sN<8dQ2?!sN+D!ts?1j!sN+E!uC@x!sN+F!sN@z!sN+G!{^$:O1S>HO3S>IO3S>JO3S>KO3S>LO3S>MO3S>NO3S>OO3S>PO3S>QO3S>Rg01mKS>SfgfbQ1mQ;\Q1~Q;]f=!$p7&]O2S>!%m2%Q;Zi2l4accqpB212lS>U!s@&!#?#A!#^<93!#8/@!$z@$!'5hR75Q1\Q;lQ!'5J1d!&Si&!u2%O:Q>;fgQ!}x8e!}x0dQ!%n50!%nM1Q1_Q3J!}x/`!}xDS>V!%`L$>W!$m3%!{S$O2S>XeQ!s&'5!xq$><Q>>Q>QQ!wn$dQ1`Q<8Q23Q81f?!$u[&1O2S>Y!wT&<6!wf'Z!wf_!#C\@vQ4hQ!$jo'!sSA!$e2$!$ZT,!x8H1\f0Q<B!#Gx$<CQ6v!x?0f!x?K>V!%]?$>[!$Xz%!|J$O2S>\eQ!s&'!w2,?Q>P!w2$Q:}Q2HQ!%\7$<Q!'He+!$e`'80!#3Z'1S>]f:!wU&>!|E$^!wC&!#IU_!%#[%Y!#IUB1!$gk+!%$@'!#Ig&!x|'_!t_&3<!+]L'!+\/&dQ!+\/'3MO2Q3@!&r+%!+[z0!+]X&!+[z-!%|7%3N!sV&!sT'D!+]\%!+[p0P!x=%3PQ!+[f2!&r|$!+[f/!&rq%>`Q!+[f0g!sQ23@!%O;%f!sM,2B!s:&S>a!sJ$R!s+$<Q1_fjQ2;O2!uy1Q:e!uz,:f!uz$Q!%`8%!u{0!s;'!+^x1Q1_fl!$Lv$>!%Qr%>c!v9%>c!v93Q>!+bM7Q1_fm!sj&!&vK%>e!vO%>e!vO3Q>!+b-2!%Z]$n!sg&!vn&!vX0Q>!w+3!tC%o!sZ&!vw&>g!ve-Q!s<'!sT%!%[]%!s4$YQ3[Q3\Q3]!%T6/!#KY1!+A>$!+C~+G!+H[/1~O2S>h!sC'D!s/'@!s+$AQ49O3!+O%2!sy4M!s\3>hO3!s:'K!+H;'!sc&!}F%!s7%!}J'!%Sv$!+?I,\f3!%SwO!#k:\!+6IIsQ4lQ!+=icQ!+<qK!#ly$~Q6eO3Q4q!s7'!+<g&52O3Q4s!+<YL!vA_!+5wIy!vA~!vA7~!v6-wQ4y!v'8!ulV9DQ!&t;-9CO3S>i!uzI!s[$>iQ;Y!&t>%t!sx'!#r1$HO2!tu,!+-`'!#S2F!s+$;!s+$<!s+$!$tT&!s%,!#5e%f4!#SM$4!#5N%Q!++<&Q1_f4!#6{$!++D'3!++$$!#3x'5?Q!++k64!++k2!#ZF&4!%aW$>jQ1_f5!s3&kO!#yt&>k!#;W+!s6$j!uz%!#`'4!#`71!#U5$!s+$!+%2/f0f5f<fvf6f=f4f;f3fBO!+#f$?i2m6__sat!s6%mi2n!&~d$!'~5%n!s+$!$g]$I!s+$Q!s+$R!s+$S!s+$T!s+$U!sJ-V!s+$!'}p%!s+$X!s+$!#r4$Z!sz-[!s+$!#ABA!'@m6O2S>leQ!s&'!#AD+@Q>OQ!#J@+<Q!#J@'>TQ!#Iv`!'XnB!$l'$!#IvR6jQ1\Q<Z!#IvX>W!$bu%!#H^'meQ!s&'!v4,AQ>N!#H^-n!#H^'>YQ!#HD~vQ4hQ!$`0'!v^Bj!#HD\v!#HD%w!#HDX>[!$QY%!#H9'neQ!s&'!ve,BQ>M!#H9$!%lb$!#El%!}y%oQ1WQ>o!#H;'>]f;Q>^Q!#FE-d!#CJ0f!#CI,3OO2Q3N!#F>0!#C@6P!#F>%P!#C'2!#Eh'!+{00!#Ek&p!#Bw%p!#FH3!#Eu2>a!#F>1h!#Bc2Rfi!sF,Q!s9$SQ!#B@'!y^u!#9W$!&Rj'!#9IF9D!#9I:1W!#9I/!y|J!#w'%!xY$qQ>q!#7W+q!#7W1q!t0%!zD/3!zD0!#5R$!#5vkK!#5v9reQ!s&'!{%,CQ>L!%fo%c!xZ$;fh!s~/!'t%$3!%Jp'4!#3=$cQ1jfc!#3<%>!#3<d!'N$B!%f]$!'MrR7V!wo,bO2Q!'Mg1e!~j4!$IA$!%fg%cO1O6!w/?!&zV1O2S>seQ!s&'!w&,DQ>K!vU%aQ1oQ=3!vV&<!#6l~!#6l'!%e8'!#6lA~!|a$<!#6lU=!,]4%==Q9>!w$0c!#X2M8dO!$]4$!vm-teQ!s&'!vm,EQ>J!#:[,=M!#:[~!#:[3!zB+!sSA!$FY$!#:[W7!$>y%=U!#:[[!$>}$!ve+ueQ!s&'!ve,FQ>I!ve/g!ve~!ve5!$<?'!veBc!ve\=o!ve&p!#>B\x!ve0veQ!s&'!ve,GQ>H!ve/z!vem6o!v;Bv!v;W6qQ1\Q>3!v4]z!v40weQ!s&'8J!v4%!'0G=nVS>xfgQ>V!#m8%>=Q>RO3S>yO3S>zeQ>zQ2IQ4W!#m,%{Q>yO2Q1DQ>{g01o\S>|Q1xg020cS>}!'}I,UO1S>~O1O1S?0Q5<Q2gQ2e!s/1hQ2e!#Y1$S?1Q2gQ1;Q8hO1g022;S?2!'c&'1S?3!sF-Q!s422Q6VO1Q2h!s9'!#jK&S?4g023@S?5Q5HQ8jQ9Sg024LS?!'99$!#uz&!#kQ/!#ki1Q:}!#kj+!#kQ4O2Q>7O5O7Q!vS$?7dQ?7g024lp,2fxQ1xQ>}Q?0Q?1Q?4!tR%Q>7!#wi'f!tD2!t\2Q>o!t],!tL5S?8Q5m!#lx$Q5HQ5JfhQ2Rg0267Q6;Q5NO1S?9Q2gQ8hQ5v!%OP%!s4+!#h?&!s9-|!s40}!s40~!s4+6<!s=,2!sg022!s403!sY,@!s='uQ6JQ6;Q2bO1!#_g$8hQ6V!s\,4!s\,8f!s/'d!s/35vQ5w!t,,:!s=-y!tR/5z!s40!ux05!ue,6J!tn,8d!tn$?!tn-5vQ60!te,c!s=-!uh063!s404!s405!s406!s407O!{&$8h!$#_@!s$GS?:Q2gg027@S?;g028FS?<!&Z{&3!'-p'?;Q!s=&x!s=$f!s=21j!sT5!&`l%3Q6V!sk3rQ23!xL$KQ8cO2!sE0:Q2;Q1~!+2U+!sa1o!sa'=!sa89!sa2hQ?;!vE5S?=Q>~Q!&hE28!+6s6!s%~!s%,9oO1!s$kS?>!s,%?O1S?!'5<%!&l%1!s=8I!s=9S!s=9TQ1GQ!t9$!&l-7!vgU??!uPEA!t=71{!t=&!sE$1S?B!sJ6!#T~%!sB8|!s=9}!s=9~!s=820!s=9!tA922!s=93!s=84!t&94!t&94!t&94!t&:4!s=95!s=9>!s=85w!s=9x!s=9y!s=9z!s=9{!s=9!w{95!w{95!w{96!vw96!vw96!vw96!vw96!vw96!vw966!s=97!s=%!&uX0!s$c!t4$XQ6D!s/'B!s/'?!s/'L!s/'P!s/&9c!s/'f!s/'i!s/'l!s/'q!sS4w!s/'z!s/'}Q2hQ9X!#7;6C!ts3!$=;$9XO2S?DQ!&n=$!tc%6D!vK%!s=3B!s=6L!sT9L!sT9?!sT9?!sT&hQ?D!$021?C!tz&>:Q8hO2S?EQ30!s4%Q>C!#;F+!s=/B!#;#1!sB/?!#:`1E!t?+9S?FQ8MfiQ2IQ2}g029LS?GQ4W!'PK$2S?HQ30Q!s9,Q!sW$O4S?I!#H_$?Hg02:U!#EF+5<!#EI%!#F{,Q!#Fv$?8!#F4%S?JQ!'QW&8Q?IO3dQ5!$6n$:Q5JO2f6f5f4f3f2Q2LQ>{Q>y!s+$xfjQ5jfh!$4J/!#FQ&!#FA&!#FY1Q1_Q3M!$4J-cQ!$4JC?Kf0O3i2o1lpB012of1Q>|!u\7JO7f0O6ON!+\2+1pg02;VS?LQ?Kg02<[Q?FO1S?M!+TE$pQ2d!$Fr%!,yc$2=_g02>gQ8jg02?oO2Q?MO2O2Q2iO3S?NQ1!'Q5&2f!w]$OQ1Efjf!+[-2W!tJ%A2S?PQ1xfiQ?KQ?FO4!+]b%j!+]N'hQ5Jfi!+]b00Q!'M;$!u'$B6!u'&QO2O1g02C8S?RQ?Kfig02D?!sD&SO3!+^<%!#ce$i2p1R!vQ$pO2!v1/Q?LQ5jfi!x%0!$D71!x93!x%$O!x%/d!x%FTQ!w/0!v\+!vS%k!vS8Q!vN%jQ?T!vN/k!v:+iQ5Jfj!vN:TQ!vD%Q?RQ?TfjQ!v54!v0%!+bE>m!s}+kQ5Ifl!+me25Z!+bF%S?UO!'UH,!+bI'h!$-~$?VO!+bI5fO!+bI8g!%1c$?WO!+bI8i!$Tr$!+bI;m!zM%XO!+bL>h!&6k$?Y!+a^9j!%lb$?ZQ!+bL'?V!#pU+!sV1?V!sl=rO2S?[!sl&3Q!sd7WQ23ff!sc61jO2S?\Q23fg!t&7xO2S?]!t&&>`!#ld$?^!sQ7zO2S?_!sp-!+b;4?Y!+ae7?ZQ!+`x6?V!sT9[!sT9!+lr8?\!s=9]!s=9_Q!+b;:l!+b;3m!+b;jf0!#33/k!#33/j!#3;1!$Pd1Q?!']q&f!#3'E`!#3'<!{42!~}-lQ?`!~}/!}j0J!}j3!~}+`!~}/`fl!~}5!ui,l!ui0k!ua2!uy2!zI$a!#5v-g!uqFaQ?Mf1!uq5!~0%n!#5v>mQ?a!uw/n!uc+lQ5Jfm!+{J56x!sZ$!uw,afm!uw3!#5n>q!su+oQ5Ifp!t1%!#5Z6>b!#5P6j!#5P9k!#5P%b!#5P9m!#5PAq!#5P$c!#5P?l!#5P%d!#4b9n!#5P%e!#5P+!$AL&!#4j4>b!sl=rO2S?f!#5P&V!#5P6bQ23fj!sc6!#5P$gQ23fk!t&7xO2S?h!t&&:g!#5P%i!sQ7zO2S?j!sp-!#5P5d!#4z8e!#457>b!sT9f!#4c8b!s=9g!s=9h!s=9j!#5P;p!#5P3q!#5Pm!~_%n!~_0m!~g2l!~g1!wX$~!~_/i!~_DQ?Mf3!~\51Ef6f1O2Q!{92!~\-pQ5jfo!tn0n!tf2!t~2Q?!#4h,!#4GCk!#3a-!~V0J!~V'!s:'4!#3a&k!#3a-kfp!#3a3!u]57!$iX$Efr!#5A>qQ5jfp!uc0o!u[2!us2!}1$U!wS/k!ukFl!uk/r!uW+pQ5Jfq!uk15!uk'l!uk/lfq!uk1!#6L>u!ss+sQ5Ift!#6L<:r!#6L6n!#6L9o!#6L%m!#6L9q!#6LAuf!,$ABp!#6I%n!#5[9r!#6I%o!#4W&s!#5[5:r!sd=rO2S?!->'&;1!#6A6mQ23fn!sc6!#6A$qQ23fo!t&7xO2S?r!#83'fo!$83,?s!sX7zO2S?t!sw-!#6H5n!#5r8o!#5,7:r!sT9!-EV8?m!s=9q!s=9r!s=9t!#6H;t!#6H3u!#6Hm!~O29!~O't!~O?tQ5jfs!~O0r!s-&p!s-&qQ!~g0Q?sQ!~h+!~GDu!~G/!}>0J!}>'!s:'8!~G'u!~G/uft!~G2!u2+uQ5jft!u20s!u&2!uB2!zG&p!zG,!uR,!uADv!uA/v!u,+tQ5Jfu!uA19!uA'v!uA/vfu!uA/!#4`>y!sq+wQ5Ifx!#4`<1_ft!#Rb%w!#4j6r!#4j9s!#4j%x!#4j9u!#4jAy!#4jCt!#4j%y!#4+9v!#4j%z!#R_,w!#R_;w!sl=rO2S?{!#3n+u!#3n-|!sn2xQ23fr!sm6!#4|$}Q23fs!t47xO2S?~!t4,s!t4-@0!sX7zO2S@1!sw-!#4|5y!#4N8z!#3a8w!sT9{!sT9x!s=9}!s=9~!s=8@1!#4|;x!#4|3y!#DFn!~A$wQ5jfv!~A0u!~I2t!~I1!wd&r!~A4q!#DRE!~>,!}70J!}7'!s:'<Q!+36'w!tk0v!tc2!t{2Q@0!t|,!#3wB@2!#3C,@2fx!#3C0!tu$z!ta+xQ5Jfy!sD$S@3!s=+=Q5Og02EBS@4Q!s%7fy!~O,9!#c{%FDS@5!|~&2S@6O3!sJ&w!$pV&@5!}k,!sb%;O2S@7!}u-2!s\%@7O1Q!si1r!si3fv!s^/S@8!sT+t!$@f&!sT$fs!s|'!so$!$=B%!sA%tO2S@9!t5/x!t54t!}i/:!sr0!$7A%!sh$!w$%S@;!%5N'!w3'!vw0!xq+x!xq0w!xi2!y%2Q@:!y&,!xqD<Q?9!xq+<fyQ?=!xq3{!ta+yQ5Jfz!zh1>Q5OQ!xi;z!uu&v!$z%&!wn-x!xY:v!xY&=!xY6=!si4!xY5w!xY1>!sT+u!xY+!x4,x!xR1uO2S@?!t-/!xR/?|!x@-!%5V&Q!sV$!vO%!#4>$ef0O1Q@;Q5KQ5!$O$$:Q5JQ1:!vo&}!v[+{f0f|!vn1@!vn?|!tK,!vn4z!vn:x!vn&@!vn6@!si4!vn5y!{:/AO2S@B!{=/!|L/vO2S@C!su-!v{0wO2S@D!t;/!v{&>!s:/!vs&D!vs-012_f1Q5If0O6!vb&|!vO+zQ5If{!vc1?!vc?{!u3,!vc4y!vc:w!vc&E!vc6E!si4!vc5x!zS1F!sT+v!v`+!z5,y!vV+C!s|/!vL&8!s:/z!sN,!}j&5[Q5\!z3'O!z3+p+01@!v>+}Q5If~!#7r%G!s=+Bf0!vT<~!wi,9O2S@H!ul&S@I!s@&|!#BM$@J!v]5z!v]&K!yb/LO2S@MO3S@N!vf$KO1S@O!s{&P!s{,rO2S@Q!vo2{!sp/RO2S@SO3S@T!v9,?O2S@UO1S@V!z?&xO2S@WO3S@X!t++1jO2S@Y!zc+yO2S@ZO3S@[!tP,!s_$\O1Q@BO3S@]!s@,zO2S@^O1Q!sZ%_!zr4Z!zr-~!w/+|Q5If}!zr1AQ5Z!wD<}!uN,!zr4{!zr:y!w;&`!zr6`!si4!zr5z!w%/a!#5Q0?!}\,!sh'!zr'W!s|/!zr&F!s:/z!sN,!vL%g02GAS@b!#Ks:p+01B!vF'!{/%5Ip+01A!#K|?|!uv&cO1S@dO!#L#3z!#L#9{!yR&eO1S@fO!#L&6}!#L&%S@gO!#L,8!u&$!#L0C|!|[&h!#KB9~!|a&i!xG,@!$i@-@!#hG1@c!so=!|U$k!xM,}!sn/l!sn2eQ23fz!sm6!|>%mQ23f{!t47!|9$nQ23Q@R!sF7!|?$o!se-!#Ky4@h!#KK7@i!#J^8c!sT9k!sT9!#j-8@!#Z68@n!s=9o!#Ky:!zS$!#K|2!xy%!#L#gfBQ@b!|+6A!#3L'~!|%&@!#3c0C!$$w+!|:/1EfCQ2UO2S@p!{d,!|D$qO1S@r!{d/!sS%YO2S@sQ1Lfy!|N1!sE%\O2S@t!sr&z!|X&uO1S@v!sS5`O2S@w!}e,!|b&x!|b51EfE!#\]%!w&%!|hC{!|h&!#Ur:}!|h&!#Ur,@q!#6#,!{u1q!sl=!|e$!#Ur,|!sk<u!#9V$!sj5!|b%|!}%9}!|b&}!|b$a!sF7!|b$~!se-!|b6!#U]8@!#U]8@q!sT9!#U]8@u!s=9|!s=9!#Ut8@~!|b;SA0!{7$!|e7A!|eaQ@_Q8O!#AW-!#AC-Q5ZQ!#=h'!zy0B!|B$Q@OO3SA1!sA3YO2Q1LfxO1O3SA2!sE3\O2Q@VO3SA3!sA3`!s`$!z}&!{s%A4O3SA5!{v6D!{v-@!{v5SA6!y@+Q@_Q@H!{&'SA7!s@1J!yq$LO5SA8!s@1K!sZ,9!s@1Q!#81&SA:!s@1U!#BI$5SA;!s?1Y!{f&SA<!s?1\!sr$AO5SA=!s@1^!sY+>!{>:H!zh9J!y{9K!sT9!,w[8@U!s=9Y!s=9!$1~8@^!{>;f~Q@_O3SA?!{<3@!{<-SA@!sB+!#DL:!#8P$1LQ@hO1SAA!#Gi$AB!s9$iO1SAC!#C_%@jO2SADO3SAEQ@d!sO&F!sO$kO1SAG!sO'lO2SAHO3SAIQ@f!#GC%zO2SAJO3SAK!sY$mO1SAL!sC&{O2SAMO3SA!#IE$nO1SAOQ@SO3SAP!s9$oO1SAQQAMf1O4SAR!/Fg5SASO2SATO2SAUO2SAVO2SAWO2SAXO2SAYO2SAZO2SA[O2SA\O2SA]O2SA^O2SA_O2SA`O2f0Q8OQA1QA`g02G[SAa!}q-Q2deSAbO2SAcQ!#Y['}!#Y[/|!s-&z!s-&{!s-&y!s-%Q@A!s7&x!#Y[DAdg02H9SAeQ?:QA!%kD$1Q@Of>QAbO!'OB$:Q@OO2O!xY%:QAcQ@OO3!#O/%@r!u5$DQ1:f0Q@dO!,+L$_!s`'rO2Q@pf0O6i2q1!'l4$q!uy$2QA_Q!ut/Y!ut%fO2SAg!ut&AdQ!tj&f!tj&!#4n$f>QAf!tn+!#5&%!tr-g!#5>'!tv&!#>T$!tz/!#H6&!t~0!#>{%2Q@sf0!'n]%!t}%3QA^!t}0\!t}%hO2SAi!t}4h!vi'Vf>QAh!vi,V!tu/iQ@V!vi,v!vi0f!vi3vO2Q@t!te25QA]!te0`!te%!|]$k!te4j!te&A4f>QAj!te+A4!te/kQA4!te,x!te0g!te3xO2Q@w!te26QA\f:!s1$7QA[g02I=SAlQ1xQ@]!#8@'Q@^Q@ZQ!s>&[!s>-\Q@B!s>'X!s>-Y!sV-T!s>-UQ@W!s>'P!s>-QQ@S!s>'N!s>-KQ@6!s>'I!s>-JQ@Mg02JKSAmf~Q@H!sB,1h!}:$!$w7=!%,b?2Q4q!+Be+!$vsE!,#q$4Q74O3pB!$vn%{!,4b'7QQ:AQ:Cf0f{fmO2SA!%A^$?SAoQ;QQ;S!s@$lO2SA!&z;%SAqO:QAoQAqQ;}Q<0f0f}fqO2SAr!sH'sQ2LQ8CQ23Q8!+d-%Q@z!,-n'SAt!%y:%012^Q<2Q<4!sl$pO2SAu!sl'vQ?6Q1<Q@MO2SAwg02K`SAx!#=d%2SAyO6!t71!,C3&@y!%dn$AzQ@z!$|z$AtQ@y!#AQ'^!+8~Xp+01!,sx%A!#Z@$SA|!%:l%A{O!+9+2p+01E!sU&!#QE$O!%Fx/SA~Q7`!s{&DO2SB!+`,%!s9$!su1!sr&!sj5B1!sj&F!sj&2!sj,F!sj5H!sj83!#=e%!%ycU!,C8U!,e=%!&\e'B4Q7lO7SB5!%Nz+!s}V!%i+$!%Nz';wO3SB6!%<WMB6Q7m!%<W$!|r+!&\~R!,mc$kf1O2SB7Q7rO2SB8!s>&;RQ!'P}&1_Q;!#G+$Q:B!wW0!&\l,p+01Ip+01GfrO3SB!%LZ%!s+$!,D;`AwQAyO6O=!~$&<KQ<LQ!~\+B:!|g&1~!}x-q!}x,B;!}x0NQ<PQ!#3$'B<!}p'6O2SB=QAx!#uc'B>O6SB?!t,1!v;$AzQ@!%?r%B;!}c1!#61A!yB\!+8e'!%9WAM!y%2!#6wE!x^%lQ6i!uI%<ZQ74!xV&!#7+2B=QB>!wS/gQ<iQ!#6M'B@!#6M6{!wS-A!wS0kQ<mQ!#6E'BB!wS'SO2SBCQ!#6@%RO2SBDO6SBE!#6C5AzQ@!zh&BA!#68`A|QA~QB0QB1QB2Q!#3r]!~~q<bO3SBF!~~OF!&5`$BG!#3%^!~l/!'00+Q<f!~l$SBH!~o<Q!~_nBCQBD!z2-;<Q;>f0fzfkO!+#`&BI!z77u!z7-J!z7/=0Q=2!si$j!si,K!z<'WO2SBL!z<%fxO2SBMO6SBN!z;:u!z;&J!z;~!z;P!z0:B4!yPG52Q4|!,XH2BOO7SBP!#;:o9O3SBQ!{:OQ!{:&R!#;=aB!+0q&1!-fC$0O2SBSO2SBT!{V-!+D:+<!#m{$SBU!#;GAF!#;G$nO3SB!%_v$!{fhLQBM!{f-=GQ=H!#6r,W!{a7|!{a-X!{a0JQ=L!#6r,Y!{\'ZO2SBZ!{\&yO2SB[O6SB\!{\:!,b,%BX!#6q~!#6q~!#6q@50O3SB]!z]O!&W:%B^!#6qj!&p}+Q=F!zA&_!#6q~!#6q+ZQB[!z1/`Q=b!z1-`!z17}!z1-a!z10dQ=f!z1-b!z1'BO2SBc!#=}&AO2SBdO6SBe!z2:!}I&Ba!z2~!z2~!z2C=\O3SBf!z2Of!z2&g!z2l!'Kc'Q=!-c<$SBh!z2~!z2-cQBd!z2-:VQ:X!z2-i!z27~!z2-j!z20wQ=y!z2-k!{:'SBl!yt:!+2P%Bj!yt~!yt~!yt:!,w-O7o!yf&m!yfk!,vO+Q7t!yf&n!#4r~!#4r58OQA8QA!#_/']!#pw'!#_w3!s>+!#_w1!s>+!#_w1!s>+!#_w1!s>+!#_w1!s>+!#_w$mQ@IQ@J!s>-LQ!#_[];xQ4q!&;v,!#_[I<BQ<B!#_[,}!#OU'!&9`$@LO2QAsQAvO:!s-%QB:Q!#Rx7!#^|%!}F$o!#S'/z!#GA~!#GAb7{!vwA!,N^%!#[M+p!,xXa!&@;$!#8H'6eO3SBq!#8HNqQ;O!#Hu$!x^+!#G0T7|Q1\Q6v!#[J$!-%T+<3Q:w!}o+:wQ31O2Q;~!#F{>Gp+01IfrO!,xVl!#Vl,!z4%@Q!#UY7Bo!#UY/z!#Z-~!x%&!%|MO!wh-!#Z-J<C!%|N-<B!#Z-/!}W,!#Rz,!v@%IQ!#Q^7Bo!#Q^/!}C~!}CeBOQBpO7SBs!|qf!#PpI!#Pb$!|X^BSQBrO2SBt!|Q,!#PQ&BU!|IBF!|I%pO3SB!#@@%!s+$!#PFk!y2%WQ!#O47Bo!#O4/!|L~!|L+!%r>O!|LY!%r?,!|L=!#LU+!v@%`Q!#KB7Bo!#KB/!v@~!v@+!%qqO!v@Y!%qr,!v@=!#Hc+!v@%iQ!#Gf7Bo!#Gf/!v@~!v@+!,5u'!v@Bv!v@]6!&15&3!yZG8OQA9QAY!#E=,K!#~69K!#~69K!#~69K!#~69K!#~60mQ@NQ@K!s>,!#}Z`6fQ4q!#n8,!#D}I6iQ6i!#}Z:B:QB<O:!s-%!#=g;!#qy$;]O2SBv!#=r/q!#NX~!#NX~!#NX-!#q\$!#l?I!#l1$!wL+!#NJZ<O!#l1'BHQ:n!#N?~!#N?%!#@&'!x[&!#@&:v!#@&/!xP~!xPOP!xPg!#?cN!xP\T!xP-!#?X+!xP=!#hhv!xP&!#?H:v!#?H/!}z~!}z~!}z9!#==H!#g:$!}zg!#g:&B_!}z~!}z-!#:|'!xP&!#AX:v!#AX/!xP~!xP~!xP9!#efHBg!xPl!#eX%Bh!xP~!xP-!#Ch'!xP&!#Ch:v!#Ch/!xP~!xP~!xP8!#dPI!#dB$!xPg!#dB&Bn!}z~!}z78OQA:QAX!#Ex,!$UT%!#Ex3!s>+!#Ex1!s>+!#Ex1!s>+!#Ex$mQ@PQ@Q!s>-RQ!#E`]<cQ4q!#Yj,!#c_JvQ<v!#c_>RO2QB@QBBO:!s-%!#@3;!$46%1O2SBw!#@>/{!{p~!{pN!#X{aj!#@>S!wT+!{pS!#Xp'l!#@>-<h!{p;!#X`v!x[&!#@>:w!#@>/{!#R+~!wA&!#X`O!wA-!#R+Kw!#X`/v!#R+C!v@&!#>-:w!#>-/!v@~!v@+!#X`O!v@Y!#X`-!v@<!#;v+!v@%!#;v:w!#;v/!v@~!v@+!#X`O!v@Y!#X`-!yZE8OQA;QAW!#9f,!$gz$!#9e3!s='!#9d1!s='!#9c$mQ@TQ@U!s='fxQ!#9I];:Q4q!&Yn,!#9II=<Q=<!#9I,z!#9I0fxO2QBIQBKO:!s-%!#3k;!$?G%1O2SBx!#3v/u!#9H~!#9HK!zFW!->?%!$ZT'!$RJ$y!#:9`~!#N#S!xD+!$R1W9>f1O2!$R-%z!s;&=1!#N9-;=!#:K8!$Q~,F!#l=${!y4%!s+$!#NIk!yn%!#7A:x!#7A/!yc~!ycN!xri!#NIN!xr[!x`0!#NI+!x`;Q!xPo!#9Q+!xP%!#9Q:x!#9Q/!xP~!xP~!xP8!#NIO!xPg!#NI,!xP~!xP,!#;a/<QAV!#;a,!$|D$!#;a3!s='!#;a$mQ@XQ@Y!s='fyQ!#;J]7UQ4q!#EQ,!#;JI7WQ7W!#Mm<!$Is$|QBWQBYO:!s-%!#4];!$K3%1O2SB}!#4h/|!#Ai~!#Gp%!#E'O!&u0P!yy%U!#E'-!&u11!#E'7!vK%!~X;}!~X0!v@~!v@+!#E'O!v@Y!#E',!v@=!|H0=QAU!|H-!%,M%!|I'm!|F$\!s>-A!|4_=]Q4q!y@-!#DXJoQ=o!#V{>AO2!{|$bO:!s-%!xe<!$M4%1O2!xm0}!xm~!&r4'!xmO!vB+!xmNp!xm/=o!xmH>QAT!xU$]!xa$^!#5ae6nQ4q!ud-!xSJ6!u5$!xS7B|!x=$kO!$}l$?QASQ1:Q26g02M0QA0Q25O2O!/2~$=Q@4QANQAOQ@Sf1O4SB~Q1!'10$=!#E'$Bf2O1O3i2r1o!tT$rSC0!sc-KQAL!%0^&C1Q!sB0IQ@fQAJ!sB%2!sB1FQAGQAH!sB%3!sB1!%2x%!sB%4!sB1BQACQAD!sB%5!sB/p+01AQAA!s`+6!sD+p!%C8%!tn%I!s8/O2QC6g02N8SC7!si%@h!si$!$}N'}foO2SC8!|U'!|6$!$qm-!%A;$9O2SC9!$O?+C:!$O?-!$~%&}fnO2SC;!wu'!$>i$!s{02!,lp&C9!,N+%2O2SC<O2Q1gQC<QC!,N^$1!#B[Y7`Q!${s%SC=!u9$hQA}!$|J7G!'Ef$!$zo5C>!${[%!${y$SC!+\~$h!s9$!${[4G!sj8@!sj&!${y$SCA!sj,H!sj5J!sj8Bp-0!s%+Q!#Mg%!}G5!-6^'1Q;0O4SCC!#Q?C!0fY9!#5&8;k!s@;!-f;95O6SCD!s[R6O6SCE!#6V;!'&PVt!s+$~!$qc$CFQ!'y[R!sg%C!$qo$!#7-'SCG!uQR7O6SCH!uQR!0^-C!tq-51!tq1!vdx=\O3SCI!vd[I!tq~!tq'6mO3SCJ!tq[J!tq2!x=:8O6SCKO7!x{%L!s,%M!s6%O6!#Nr+!|s9;kO6!#MsH!s+$!'T#$fi2s4__p!#6q$si2t4__p!%:e$ti2u4__p!%dG$u!#3:81uQ;mQ1uf3Q1uf4Q1!1Va$\Q<ff!+%3'BHO2O2SCNQ1uf5!sJ,=F!sJ-_O2O2!sB-_!sB-h!sB17t!sB-nO2!'UH%!t2$O!s,%P!s6%Q!0[G&Q1pQ!,`?&;R!sA0!#PV4!s+$!'TS$f!s+$s!s+$t!s+$uf0Q5@!tX&!#8A$H!%Y%$CQ!#9r%=O2SCR!#9r%RQ1_QCQQ!+17'CS!sc0!,4[%CTQ!sY2TQ!,<4'CU!sY0K!%XV$CV!sY3V!t4-W!sP%CR!t3$f<O!#<{%!s+$!$T[h7O6QC5QC7QABQ@iQADf1!%<,&p+01@fsO2SC!'Gd$?!#GT0!#>D%!sM$!uE&Y!#>G,Z!%<:5!sy%rO2SC!'HG$?!$mt%ADO2SC\!$mt&jO2SC]!%<51!#>`+YQ!#>V-ZO!#>V^C=QC>QC?QC@QCAQ!#<H7!#fNU!#<5O!#3T94O6SC^!s[;<@!s@;!#<O<<u!sZ<!#<N;=T!s@<n!s@;>2QCH!#5M%!s$,!#5WC<@!#5WOf!#5I$!#5A$!#59<uf2Q1uQ<D!#5;&Q<x!#5A'=V!s+$qQ1uQ>4f!1]<3!#4,/1\Q;~!,Tf+<3!#44F!#4-;CSQ!~t2!-__%C_!~t3!,vX,C`!~o&Kf<O!v8%!~ogC\QC]!~o'4!~o$EQ@c!#J2$!%<t$!#J&C;O2SCa!~a-b!%<{4!#IzIa!~@0b!~@~!~@%!~C6!#GRr!}L=!}2=<YQ!#>}L<Y!#>}V!|RIC!#>_0<[Q!#=67!,J%&<OO!#=6dCSQCWQC`!#;L~!#;L,3!{[$FQ@kQAHf1!%@|%!#;AFrO2SCc!{^-d!%A-4!#;62HO2SCe!#;6&lO2SCf!#;6;c!{t0d!{t}!#;9~!#;90!#:v<!|6X!#:v<H!#:vrK!#:v4SCg!}SDu!#:ybi2v4__p!0|J$v!w|9!#;2%!}`/x!#I$'!#;116!#;1;SCh!#Iy&h!#;4,l!#;4Y!s+$v!#;:-!~5$!#:e,8SCi!|,%!s+$!#:haeQCf!~3'2!~3$IQ@eQAJf1!%D}'|fmO!0/5'!~86f|!#J/%j!~5-k!%E+6|fl!sp+!~:&JO2SCl!%<K%zO2SCm!~9<j!~90k!#;/~!#;/~!#;/b!}]=!#YI<=;Q!#Si$!#;gJ=;!#;g~!#;g-!}#%CN!}#$>Q!#R1$!#;v5!,7O&=1!#;vfU!#;v4H!#;voClQCm!|i'1!|i$KQ@mQAMf1!%F$%!#;vE1jO2SCn!|g-o!%F24!#;v2MO2SCp!|b&{O2SCq!|b<n!|b0o!#;u~!#;u\!#9%D=T!#L|cB!#8y<!#82'7^!#82+=K!#82_Q!#7mnpQCq!z&&B~!z&$NQ@nQ@Sf1!%Ey%!#BzFxO2SCr!z&-s!%F'4!z&+!$i{%!ym:r!ym0s!ym~!ym~bQ=n!ym~!ym,=a!ym-e!ym~!ymQ!$oN&7O6QAR!ym$PQ@o!#4q$!%E\$!ymGzO2SCt!ym-u!%Ef4!ym+!{1&!ym:t!ym0u!ym~!ym~bQ>2!ym~!ym,:W!ym-x!#4\~!#4\Z!u=$!+kt%QA?eQ1:QA@g02OCSCvQAMQAPQAQf1QCvQ@S!$#p$!s4%AM!$#A$!s4&J!$#3$!s4&H!#~}$!s^&6!#~o$!sB&D!#~a$!sB'p!#~S%f1f0O5!s$1!tm/!+k[>!s$%i2w3Hms!u\$w!s+$[!s2/i2x4__rc!s4$!-K{$wi2y4Hinv!s4$y!-R]$n211100001012!s/$0!&dq$[i2z3Hfr!s3$z!sSE{2H!'L~${!sRC!s+$3!sL'0!sL-!1<v$i2|1e!u-$|i2}5Hacc!u]%}i2~4Hac!uK%~i304HsokpB2130i313Hf!xd$31i323Hv!s3%2i335Hpin!sk$33i344Hsc0!s4$4i353Hs!sx$35Q5O!&,#'[Q5J!s3-2!2@%l!2?YAQ5l!2?ZQei362NS!u:$6!&zB>`!&Bj'^Q1LQ2QO1f!&Bn$Q2S!&UI7[!#ar%!&zG7Y!&UF9Z!#N`%!&zG:\Q!&zG@`!&KSC[!#ee%!&KS:!-;d%C!&KS,C!&zG;Cw!sl=rO2SC{Q23Q7L!s\2xQ23fY!s[6!#Gl$|Q!2O?$!sz5xO2SC}Q23Q36!sF7zO2SC~!se-!&C+4C!&KD8C!&KD8C!&y{8C!&KD8C!&y{8C!&KD8C!&KD8C!&KD;f_!&y{3`f!&y{ieQ2tfXO1g02PKSD0fX!05q$tfZO1QD0fZ!s6&Q2M!s7$!s-$O6i372Ei!|N$7i383RsspB0138i393Rz!s3%9i3:2Rn!s2$:i3;2R!s>%;i3<2Rz!s2$<i3=2Rf!s2$=i3>2WN!s2$>i3?3WS!tw$3?i3@3WS1!s3$@i3A2WF!s2$Ai3B2C!sX%Bi3C2S0!s2$Ci3D2Z!s2%Di3E3AmS!s3$Ei3F3AmZ!s3$Fi3G3Am!sq%Gi3H3DN!sM%Hi3I3DN!sM%Ii3J3Df!t4%Ji3K3DZ!sM%Ki3L3Df!s3%Li3M3Df!sZ%Mi3N4HNI!s[%Ni3O4HNF!uD%Oi3P3HN!tE%Pi3Q3H!u^&Qi3R2H!su%Ri3S3HZ!s?%Si3T2H!t%%Ti3U4HFA!s@%Ui3V3HFA!s3$Vi3W3H13!s3$Wi3X3H15!s3$Xi3Y3H14!s3$Yi3Z3H2!s3%Zi3[3H2!st%[i3\3H17!s3$\i3]2H9!s2$]i3^3!uE'^i3_2!u6&_i3`1!u$%`i3a2ZP!s2$ai3b2!td&!1Bp$pi3c1M!s7$ci3d3RNG!s3$do").
Qed.
End FXG.
