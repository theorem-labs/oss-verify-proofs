(*                             speed edition (proof only, statements SAME): blk_FS's run by a text-local symexF_open (one sentence per assertion), a text-local #[local] symexF_acc_hook0 fast path, keep_arith / empty-context fast paths before bval's mlia and slot_adds' side lias (the originals kept as the last alternatives), and blk_FS's destruct ty slot sentence one case per sentence; c13 worst sentence 0.90 s u, was 7.24 *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's type switch (            +0x57c, CODES +0x5c4 / LENS +0x588 /
   DISTS +0xa78) and the fill set-up (+0x5dc .. +0x630), ending in the main loop's invariant: the kept registers [KMb]
   (KCb without s8 / s9, plus a3 = root and a4 = max), the loop state's registers [MSR] (t6 = sym, t0 = drop,
   s8 = huff, a5 = len, t5 = the table pointer of next) and the frame slots [SVM] of s1 that the loop reads (the
   DISTS / LENS flags, shadow_of (&table), used, base, extra, mask, low, match, 1 << curr). Plus the slot-store
   lemmas of ITMEM's fcells (a new slot, a slot replaced in place) and the reordering of the slot list. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA It6a_1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_It6a_7 () := KReplay.lz_vm "#$t4C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr24I6AF5ItFpA4fi_SC9!svULibA5ExecF3rngK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!v=n5fi_SsC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!x5rF!unrFs!swrs1!uhrI!v}=sub!u4rIsI:!swT8ZlibSpec6zmodel<InflateState8codetype00I!|N?0I45stdpp9bitvector;definitions2bv00!}7>N02!t,,4Init9Datatypes6option00C!uRe6ZIface3arrC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!wmh6It6a_13KCb!y&=mul!v#25Logic2eq00C8!uwUPropExec4getrK!wkD!#4l,!tL-4True01C!se@4BvWf!#7MU2E1:SymEx2Expr2zw!uw83and00!vW<2le!wkn73MTR!svkMemA5ITMEMC!{I;3app!{f<4prod!}5/!sc3nat00!utpTSV!svpSV!~[?Z01!xF>t!wNo7ITM_map!zeY6MemRel6mapped!}^:x00I!#@:_7mstepsF!xBe3D6A6Segs6a8s6a_segs!#3J_mkst!tcn7s6a_rom!z&pKMb!~hqSR!#9oe;ItableModel7itm_st!}iqSVM!tur8itm_used!tvo4lowv!#=_l5shl3!#>y<4bool00!~LY9!#:3$Tac6reg_inK!t5<list!#J<-!sF81K!tuA2!#5?n6ITM_shC;!sya7ShadowA4shz0!tnpib_amS!tndLayoutA8amem_rng!trus!#8z_9!s7$_ou!#:eo3ITWC!#A\7notK!#GoB2!uH`5cellsK!#?t?2!sEA1!~_m7arr_get!sxrlen!vC`4cell!shZSymAux6f!w-$!uNf8Inft!s?$it_matchK!#P3{!#CO<>pow_pos_nonnegI!#K,<!#I[<:pow!sf&C4!sJ&9micromega9SatDivModCZ_div!sP&!sWJmod!sW2!tT;6modulo!#M?72eq01!#:,;:comparison!u\>7!sL%eI!u$5:ZM!s1';!s\%!x+$!#J;=!#9q$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sound!#?XA1!sxA=!sx0C!y;<4find!#3Z|2!t%}3!}{83and!#4x==pow_le_mono_r!xlI5!}7@2!zsF8!zHE!smG3!#D@j3SHB!#?i78eq_ind_r!vz,5Lists7ListDef6Forall02I!#;f[Ex28sidecond!#IUZ!sn+c_denot!#JCb3mkE!#K/cNoVals!smc2F!#Lac3F0'K!wfi3!sn`6region01K!#b8b4expr0:!snj2!v<j5!t^j1!t^j1K!#j6?5Instr;branch_!sX$2!#[Xf9!#3]$Sym<sh_apart_sub!#5KD3!#_m8or!~v[!#hZ-!#XJd!uR16sh0_rd!uLE7!#`5^3rdn!#OkC1!#of:?!s<26BvBase=bytes_le_to_Z!#:m?3!#9~E6!#F}<add_0_r!#N>_<cell_read_at!w5E5!#=\H!#>R<6of_nat!sF<9mod_small!#A}5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#=i8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!x#6!#M;:2!xSD5Psatz06!sOK5!sOK7!sOK2!uFN1!#B?B1!#AO_9scs!#APh=!t^%_o!{<%!stb7pins_okI!#;~h0!#M:<prod!vc[!#9<-v!ujd8vb_go!#DHe8f!soj7rg!so$I!#Cbf!#I8`7flat_ok!#|L<snd!t0`6sok!t/@fs!#8I<7div_mo!$6B<=mod_pos_boun!sMBneg!sM25!#6;$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#4KJ4!#<7=3Pol!$:Y>1Z!#>UG7!#CT75False00!#@AJ>Riscv!sE+8store_ok!{[c>symex_!su'!tz3Peano2l!#cH54Znat5Nat2Z6inj_le!$/q@;bv_unsigned!#;MA7!#>o%!#@%<to_na!#7kc8!~O&!#3@V!$$k,6acc_in!ska<rng_acc_litZ!uOY7!uO%F7accs!y1\!sl'8run_accsC=!uNU!#}i;FXG5itC7f!x&c4RVal!skc;entry_state!#5`;6length!vla<!|u$F!#cI%!#7_^9sym!u$%!#V>kA!#R~F5aluop03!#;d`s!w8$00K!slg!uvk<!snj!v:a!xG-!#>{`3run!$Eo=N00!#7P@5bv_eq!#@N`reg!#41\!xU+_reg!#C]dchanged!sndsr_pins!uJ`5sr_i!#C@ainv!vyc4s_pc!sh`9mem!#Ma^!v-+_log!#[`U7CatExec6wbytes!#[@RZ_to_le_!sc%!~]c5zaluw!smd6szwrap!#|t9x01!#n[;tra!zWb6s!$,Jj!$&z'5t_symK!sxn4ItS!$09h!sy+6t_drop!syrhuff!virlen!tsrnextC>!syT!#Cc?4Walk8ITM_incl!t+x<ITM_slot_ad!$Bfo9!~k$8_eq!#]HM3!}+]Aux?zaluw_sll!#dx$!#fUD4!t>`>!#3h$32!#f7%!v\n7LBASE_A!szo6LEXT!syq7D!tuvD!tu%!x''!#cA$4List2In!$JIodfl!u1p4l!swr3EX!svqBSA!#;=76!$&r$K!#v%:2!s@<!#<589False_ind!x674incl!#W6;3eqb!#E5b:!$Mg$_sub!$Qkq=!$Qk&_pow2".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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

Lemma bytes8_eq : forall a b, a mod 2 ^ 64 = b mod 2 ^ 64 -> Z_to_le_bytes 8 a = Z_to_le_bytes 8 b.
Proof. intros a b H. rewrite <- (Z_to_le_bytes_mod64 8 a), <- (Z_to_le_bytes_mod64 8 b) by lia. rewrite H. reflexivity. Qed.

(** the slot lists as booleans: offsets inside s1 + 8 .. s1 + 120; a new 8-byte slot at o misses every slot; a slot
    replaced at o: the one at o is 8 bytes, the others miss it *)
Definition svin_b (SV : list (Z * nat * Z)) : bool :=
  forallb (fun e => let '(o, w, _) := e in (8 <=? o) && (o + Z.of_nat w <=? 120)) SV.
Definition sv_miss (SV : list (Z * nat * Z)) (o : Z) : bool :=
  forallb (fun e => let '(o', w', _) := e in (o' + Z.of_nat w' <=? o) || (o + 8 <=? o')) SV.
Definition sv_okrep (SV : list (Z * nat * Z)) (o : Z) : bool :=
  forallb (fun e => let '(o', w', _) := e in if o' =? o then Nat.eqb w' 8 else (o' + Z.of_nat w' <=? o) || (o + 8 <=? o'))
    SV.
Definition svrep (SV : list (Z * nat * Z)) (o v : Z) : list (Z * nat * Z) :=
  map (fun e => let '(o', w', x) := e in if o' =? o then (o', w', v) else (o', w', x)) SV.

Lemma SVin_b : forall SV, svin_b SV = true -> SVin SV.
Proof.
  intros SV H e He. unfold svin_b in H. rewrite forallb_forall in H. specialize (H e He).
  destruct e as [[o w] x]. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

(** the static tables' addresses (AddrA), and the slot values the type switch stores *)
Definition LBASE_A : Z := AddrA.d_inflate_table__lbase.
Definition LEXT_A : Z := AddrA.d_inflate_table__lext.
Definition DBASE_A : Z := AddrA.d_inflate_table__dbase.
Definition DEXT_A : Z := AddrA.d_inflate_table__dext.
Definition dflA (ty : codetype) : Z := match ty with DISTS => 1 | _ => 0 end.
Definition lflA (ty : codetype) : Z := match ty with LENS => 1 | _ => 0 end.
(* zlib 1.4 (                 ): CODES stores 0 for base / extra (never read: work[sym] < match there); slot 40
   holds extra, slot 48 base; match stays in t4 through the switch and is stored to slot 72 by the fill set-up *)
Definition BSA (S : Z) (ty : codetype) : Z := match ty with CODES => 0 | LENS => LBASE_A | DISTS => DBASE_A end.
Definition EXA (S : Z) (ty : codetype) : Z := match ty with CODES => 0 | LENS => LEXT_A | DISTS => DEXT_A end.

(** the body's entry slots (88 = &table, 112 = F), and the type switch's four stores, last first *)
Definition SV0 (S F : Z) : list (Z * nat * Z) := [(88, 8%nat, S + 160); (112, 8%nat, F)].
Definition TSV (S : Z) (ty : codetype) : list (Z * nat * Z) :=
  match ty with
  | CODES => [(16, 8%nat, 0); (40, 8%nat, 0); (48, 8%nat, 0); (8, 8%nat, 0)]
  | LENS => [(16, 8%nat, 1); (48, 8%nat, LBASE_A); (40, 8%nat, LEXT_A); (8, 8%nat, 0)]
  | DISTS => [(8, 8%nat, 1); (48, 8%nat, DBASE_A); (40, 8%nat, DEXT_A); (16, 8%nat, 0)]
  end.

(** the main loop's slots: used, low (the register value: -1 for the model's 4294967295) and 1 << curr vary *)
Definition SVM (S F root : Z) (ty : codetype) (used low fill : Z) : list (Z * nat * Z) :=
  [(8, 8%nat, dflA ty); (16, 8%nat, lflA ty); (24, 8%nat, (S + 160) / 2 ^ 3 + 2147450880); (32, 8%nat, used);
   (40, 8%nat, EXA S ty); (48, 8%nat, BSA S ty); (56, 8%nat, 2 ^ root - 1); (64, 8%nat, low);
   (72, 8%nat, it_match ty); (80, 8%nat, fill); (88, 8%nat, S + 160); (112, 8%nat, F)].
Definition lowv (l : Z) : Z := if l =? 4294967295 then -1 else l.

(** the main loop's kept registers: sp, s1, s3 = pb, s4 = SHB, s5 = work, s6 = lens + 2 lo, s7 = count, s11 = F,
    a3 = root, a4 = max, a2 = the shadow byte's address of *bits (set at +0x1e0, read again at the write-back) *)
Definition KMb (spb s1 pb S lo F root max : Z) (v8 v18 v26 v3 v4 : word) (regs : bvmap 5 word) : Prop :=
  getr regs 2 = zw spb /\ getr regs 9 = zw s1 /\ getr regs 19 = zw pb /\ getr regs 20 = zw SHB
  /\ getr regs 21 = zw (S + 808) /\ getr regs 22 = zw (S + 168 + 2 * lo) /\ getr regs 23 = zw (F + 32)
  /\ getr regs 27 = zw F /\ getr regs 13 = zw root /\ getr regs 14 = zw max
  /\ getr regs 12 = zw (pb / 2 ^ 3 + 2147450880)
  (* s0, s2, s10: the epilogue's frame pointer, fake frame, shadow of F; gp, tp: kept for the caller; the body never
     writes them *)
  /\ getr regs 8 = v8 /\ getr regs 18 = v18 /\ getr regs 26 = v26 /\ getr regs 3 = v3 /\ getr regs 4 = v4.
Definition kmb_list : list reg := [2; 9; 19; 20; 21; 22; 23; 27; 13; 14; 12; 8; 18; 26; 3; 4]%bv.
Definition kmb_kept (L : list reg) : bool := forallb (fun k => negb (reg_in k L)) kmb_list.

Lemma KMb_frame : forall spb s1 pb S lo F root max v8 v18 v26 v3 v4 regs R L,
  kmb_kept L = true -> KMb spb s1 pb S lo F root max v8 v18 v26 v3 v4 regs ->
  (forall r : reg, reg_in r L = false -> getr R r = getr regs r) -> KMb spb s1 pb S lo F root max v8 v18 v26 v3 v4 R.
Proof.
  intros spb s1 pb S lo F root max v8 v18 v26 v3 v4 regs R L HL HK Hfr.
  unfold kmb_kept, kmb_list in HL. cbn [forallb] in HL.
  repeat match type of HL with
  | (negb ?b && _) = true => let H := fresh "Hk" in apply andb_prop in HL as [H HL]; apply Bool.negb_true_iff in H
  | negb ?b = true => apply Bool.negb_true_iff in HL
  end.
  unfold KMb in *.
  repeat match goal with |- _ /\ _ => split end;
  match goal with |- getr R ?k = _ => rewrite (Hfr k) by assumption end; tauto.
Qed.

(** the loop state's registers: t6 = sym, a7 = drop (1.4; t0 at 1.3.1), s8 = huff, a5 = len, t5 = the address of
    next *)
Definition MSR (S : Z) (st : ItSt) (regs : bvmap 5 word) : Prop :=
  getr regs 31 = zw (t_sym st) /\ getr regs 17 = zw (t_drop st) /\ getr regs 24 = zw (t_huff st)
  /\ getr regs 15 = zw (t_len st) /\ getr regs 30 = zw (S + 1384 + 4 * t_next st).
(** 1.4: match lives in t4 at the loop head (reloaded from slot 72 after the fill loop) *)
Definition MTR (ty : codetype) (regs : bvmap 5 word) : Prop := getr regs 29 = zw (it_match ty).

(** it_not_enough at the root: LENS / DISTS refuse root > 9 *)
Lemma ne_root : forall ty root, 1 <= root <= 15 ->
  it_not_enough ty (itm_used root) = match ty with CODES => false | _ => 9 <? root end.
Proof.
  intros ty root Hr. rewrite itm_used_pow2 by lia.
  assert (P1 : root <= 9 -> 2 ^ root <= 512) by (intros; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (P2 : 10 <= root -> 1024 <= 2 ^ root) by (intros; change 1024 with (2 ^ 10); apply Z.pow_le_mono_r; lia).
  destruct ty; cbn [it_not_enough]; [reflexivity | |]; unfold ENOUGH_LENS, ENOUGH_DISTS;
    destruct (Z.ltb_spec 9 root) as [Hg|Hg]; [apply Z.ltb_lt | apply Z.ltb_ge | apply Z.ltb_lt | apply Z.ltb_ge];
    first [specialize (P2 ltac:(lia)) | specialize (P1 ltac:(lia))]; lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition itC7 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x630)); (addr! (AddrA.f_inflate_table + 0xac4))] [].
Definition itC7f : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0x684))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC2 := (KCb spb s1 pb S lo (codes * 4294967296) F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac kcb_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K27).
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc. The engine is unchanged (    (1)). *)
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
(*     (2) /      (           , proof only): fast paths for whole-context lia / mlia side goals. is_arithZ / keep_arith
   after            's                 (keep only the Z-arithmetic Prop facts); kq_clear empties the context;
   keep_arith_nodiv also drops the facts with a division or modulo (Z.to_euclidean_division_equations generalizes every
   one of them). Each use keeps the original tactic as its LAST alternative, so every goal it closed is still closed. *)
Local Ltac kq_clear := let X := fresh "kq" in pose proof I as X; clear - X.
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac keep_arith_nodiv :=
  keep_arith;
  repeat match goal with
         | H : context [Z.div _ _] |- _ => clear H
         | H : context [Z.modulo _ _] |- _ => clear H
         end.
Local Ltac slia := first [ solve [ keep_arith; lia ] | lia ].
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].
(* a read of a cell the context holds, at an address lia equates *)
Local Ltac cell_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m ?b n ?x |- _ =>
          replace a with b by lia; eapply (cell_read_at sg m b n x v H);
          rewrite ?Z.mod_small by lia; first [reflexivity | lia]
      end
  end.

(** an 8-byte store into s1's frame keeps ITMEM but its slot list *)
Lemma ITM_slot_frame : forall CB m cnt wk tb nxt bt SV o v SV',
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> 8 <= o -> o + 8 <= 120 ->
  fcells s6a_segs s1 (wbytes m (zw (s1 + o)) (Z_to_le_bytes 8 v)) SV' ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw (s1 + o)) (Z_to_le_bytes 8 v)) cnt wk tb nxt bt SV'.
Proof.
  intros CB m cnt wk tb nxt bt SV o v SV' H Ho1 Ho2 HF'.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  assert (Hlen : length (Z_to_le_bytes 8 v) = 8%nat) by apply length_Z_to_le_bytes.
  unfold ITMEM. split.
  { apply agree_out_wbytes; [exact AG | lia | rewrite Hlen; lia |]. rewrite Hlen. unfold ITW.
    do 6 apply sub_franges_later. apply sub_franges_here; lia. }
  split; [intros x Hx; apply wbytes_grows; apply GR; exact Hx|].
  split; [apply cells_write_other; [exact Cw | ..]; rewrite ?Hlen; lia|]. split; [exact Lw|]. split; [exact Bw|].
  split; [apply cells_write_other; [exact Ct | ..]; rewrite ?Hlen; lia|]. split; [exact Lt|]. split; [exact Bt|].
  split; [apply cells_write_other; [exact Cc | ..]; rewrite ?Hlen; lia|]. split; [exact Lc|]. split; [exact Bc|].
  split; [apply cell_write_other; [exact Cn | ..]; rewrite ?Hlen; lia|].
  split; [apply cell_write_other; [exact Cb | ..]; rewrite ?Hlen; lia|].
  exact HF'.
Qed.

(** a new slot (the store's address and bytes up to equality, as symex states them) *)
Lemma ITM_slot_add : forall CB m cnt wk tb nxt bt SV o v a bs,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> a = s1 + o -> bs = Z_to_le_bytes 8 v ->
  svin_b SV = true -> sv_miss SV o = true -> 8 <= o -> o + 8 <= 120 ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw a) bs) cnt wk tb nxt bt ((o, 8%nat, v) :: SV).
Proof.
  intros CB m cnt wk tb nxt bt SV o v a bs H -> -> HSV Hm Ho1 Ho2.
  apply (ITM_slot_frame CB m cnt wk tb nxt bt SV o v); [exact H | lia | lia |].
  pose proof H as H'. destruct H' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  apply SVin_b in HSV.
  apply Forall_cons; [apply cell_write_same; lia|].
  unfold fcells, sv_miss in *. rewrite Forall_forall in Fs |- *. rewrite forallb_forall in Hm.
  intros [[o' w] x] Hin. specialize (Fs _ Hin). specialize (HSV _ Hin). specialize (Hm _ Hin). cbv beta iota in Fs, HSV, Hm |- *.
  apply orb_true_iff in Hm. rewrite !Z.leb_le in Hm.
  apply cell_write_other; [exact Fs | lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia].
Qed.

(** a slot replaced in place *)
Lemma ITM_slot_rep : forall CB m cnt wk tb nxt bt SV o v a bs,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> a = s1 + o -> bs = Z_to_le_bytes 8 v ->
  svin_b SV = true -> sv_okrep SV o = true -> 8 <= o -> o + 8 <= 120 ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw a) bs) cnt wk tb nxt bt (svrep SV o v).
Proof.
  intros CB m cnt wk tb nxt bt SV o v a bs H -> -> HSV Hm Ho1 Ho2.
  apply (ITM_slot_frame CB m cnt wk tb nxt bt SV o v); [exact H | lia | lia |].
  pose proof H as H'. destruct H' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  apply SVin_b in HSV.
  unfold fcells, svrep, sv_okrep in *. rewrite Forall_forall in Fs |- *. rewrite forallb_forall in Hm.
  intros e Hin. apply in_map_iff in Hin as ([[o' w] x] & <- & Hin).
  specialize (Fs _ Hin). specialize (HSV _ Hin). specialize (Hm _ Hin). cbv beta iota in Fs, HSV, Hm |- *.
  destruct (Z.eqb_spec o' o) as [->|Hne].
  - apply Nat.eqb_eq in Hm. subst w. apply cell_write_same; lia.
  - apply orb_true_iff in Hm. rewrite !Z.leb_le in Hm.
    apply cell_write_other; [exact Fs | lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia].
Qed.

(** the slot list up to inclusion; the count bound weakened *)
Lemma ITM_incl : forall CB m cnt wk tb nxt bt SV SV',
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> incl SV' SV -> ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV'.
Proof.
  intros CB m cnt wk tb nxt bt SV SV' H Hi.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  unfold ITMEM. repeat (split; [assumption|]).
  unfold fcells in *. rewrite Forall_forall in Fs |- *. intros e He. apply Fs. apply Hi. exact He.
Qed.
Lemma ITM_cb : forall CB CB' m cnt wk tb nxt bt SV, CB <= CB' ->
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> ITMEM M0 S pb F s1 CB' m cnt wk tb nxt bt SV.
Proof.
  intros CB CB' m cnt wk tb nxt bt SV Hle H.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  unfold ITMEM. repeat (split; [assumption|]). split; [intros i Hi; specialize (Bc i Hi); lia|].
  repeat (split; [assumption|]). exact Fs.
Qed.

(* a stored value up to mod 2 ^ 64 (sllw by a3 / addw / sext.w as symex states them) *)
Local Ltac bval :=
  apply bytes8_eq; rewrite ?zaluw_sll_small by lia; rewrite ?szwrap32_small by lia; rewrite ?szwrap64_small by lia;
  first [reflexivity | solve [kq_clear; mlia] | solve [keep_arith_nodiv; mlia] | mlia].
(* the slot adds of a straight-line run, outermost store first *)
Local Ltac slot_adds HM :=
  lazymatch goal with
  | |- ITMEM _ _ _ _ _ _ (wbytes _ _ _) _ _ _ _ _ (_ :: _) =>
      eapply ITM_slot_add; [ slot_adds HM | slia | bval | reflexivity | reflexivity | slia | slia ]
  | |- _ => exact HM
  end.

(** the type switch at 1.4, +0x57c: CODES / LENS / DISTS set the flags, extra (slot 40), base (slot 48) and leave
    a1 = &table (read from slot 88) and t4 = match for the fill set-up (+0x630); LENS and DISTS with root > 9 return 1
    (+0xac4) before any store *)
Lemma blk_TS : forall ty root m cnt wk tb nxt bt regs,
  cty = Callee6i.cty6 ty -> KC2 regs -> getr regs 13 = zw root -> 1 <= root <= 15 ->
  IM m cnt wk tb nxt bt (SV0 S F) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m s6a_rom)
                 (mkst R (if it_not_enough ty (itm_used root) then ((waddr! (AddrA.f_inflate_table + 0xac4)) : word)
                          else ((waddr! (AddrA.f_inflate_table + 0x630)) : word)) m' s6a_rom)
   /\ KC2 R
   /\ (it_not_enough ty (itm_used root) = true -> getr R 10 = zw 1
         /\ (IM m' cnt wk tb nxt bt (SV0 S F) \/ IM m' cnt wk tb nxt bt (TSV S ty ++ SV0 S F)))
   /\ (it_not_enough ty (itm_used root) = false -> IM m' cnt wk tb nxt bt (TSV S ty ++ SV0 S F)
         /\ getr R 11 = zw (S + 160) /\ MTR ty R)
   /\ (forall r, reg_in r [10; 11; 29]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros ty root m cnt wk tb nxt bt regs Hty HK H13 Hr HM.
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  assert (C88 : cell s6a_segs m (s1 + 88) 8 (S + 160)).
  { apply (fcells_get s6a_segs s1 m _ 88 8 (S + 160) Fs). cbn [SV0 In]. left. reflexivity. }
  rewrite (ne_root ty root Hr). pose proof HK as HK'. kcb_destr HK. unfold MTR.
  destruct ty; cbn [Callee6i.cty6] in Hty; subst cty; cbv beta iota; cbn [it_match].
  - cbn [TSV SV0 app].
    symexF s6a_segs itC7 20%nat [false; false; false] [RVal (EVar 34%nat)]
      [(24, ELit 0); (9, EVar 32%nat); (13, EVar 33%nat)]
      [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^63)] NoRegions [s1; root; S + 160] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try cell_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-C" G end.
    exists R; eexists; split; [exact Hms|].
    split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [intros Hc; discriminate|].
    split; [intros _; split; [slot_adds HM|]; split; [rg HR (11%bv : reg) | rg HR (29%bv : reg)]|]. fr_weak Hfr.
  - destruct (Z.ltb_spec 9 root) as [Hg|Hg]; cbn [TSV SV0 app].
    + symexF s6a_segs itC7 20%nat [false; true; true] [RVal (EVar 34%nat)]
        [(24, ELit 1); (9, EVar 32%nat); (13, EVar 33%nat)]
        [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^63)] NoRegions [s1; root; S + 160] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-L1" G end.
      exists R; eexists; split; [exact Hms|].
      split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros _; split; [rg HR (10%bv : reg) | left; exact HM]|]. split; [intros Hc; discriminate|]. fr_weak Hfr.
    + symexF s6a_segs itC7 30%nat [false; true; false] [RVal (EVar 34%nat); RVal (EVar 34%nat)]
        [(24, ELit 1); (9, EVar 32%nat); (13, EVar 33%nat)]
        [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^63)] NoRegions [s1; root; S + 160] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try sh_sep. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-L0" G end.
      exists R; eexists; split; [exact Hms|].
      split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros Hc; discriminate|].
      split; [intros _; split; [unfold LBASE_A, LEXT_A; slot_adds HM|]; split; [rg HR (11%bv : reg) | rg HR (29%bv : reg)]|].
      fr_weak Hfr.
  - destruct (Z.ltb_spec 9 root) as [Hg|Hg]; cbn [TSV SV0 app].
    + symexF s6a_segs itC7 20%nat [true; true] NoReads [(24, ELit 2); (9, EVar 32%nat); (13, EVar 33%nat)]
        [(32%nat, 2^63); (33%nat, 16)] NoRegions [s1; root] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-D1" G end.
      exists R; eexists; split; [exact Hms|].
      split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros _; split; [rg HR (10%bv : reg) | left; exact HM]|].
      split; [intros Hc; discriminate|]. fr_weak Hfr.
    + symexF s6a_segs itC7 30%nat [true; false] [RVal (EVar 34%nat)]
        [(24, ELit 2); (9, EVar 32%nat); (13, EVar 33%nat)]
        [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^63)] NoRegions [s1; root; S + 160] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try sh_sep. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-D0" G end.
      exists R; eexists; split; [exact Hms|].
      split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros Hc; discriminate|].
      split; [intros _; split; [unfold DBASE_A, DEXT_A; slot_adds HM|]; split; [rg HR (11%bv : reg) | rg HR (29%bv : reg)]|].
      fr_weak Hfr.
Qed.

(** the fill set-up at 1.4, +0x630 -> +0x684: shadow_of (&table) checked and kept in slot 24, next = *table, used =
    mask + 1 = 1 << root, match (t4) to slot 72, 1 << curr, low = -1; huff = sym = drop = 0. The loop state is the
    model's itm_st0 *)
Lemma blk_FS : forall ty root mx mn nx m cnt wk tb bt regs,
  KC2 regs -> getr regs 13 = zw root -> getr regs 14 = zw mx -> getr regs 15 = zw mn -> 1 <= root <= 15 ->
  getr regs 12 = zw (pb / 2 ^ 3 + 2147450880) ->
  getr regs 11 = zw (S + 160) -> MTR ty regs ->
  IM m cnt wk tb (S + 1384 + 4 * nx) bt (TSV S ty ++ SV0 S F) -> 0 <= nx < 1444 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x630)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_inflate_table + 0x684)) : word) m' s6a_rom)
   /\ KMb spb s1 pb S lo F root mx (getr regs 8) (getr regs 18) (getr regs 26) (getr regs 3) (getr regs 4) R
   /\ MSR S (itm_st0 mn nx root cnt tb wk) R /\ MTR ty R
   /\ IM m' cnt wk tb (S + 1384 + 4 * nx) bt (SVM S F root ty (itm_used root) (lowv 4294967295) (shl32 1 root))
   /\ (forall r, reg_in r [6; 7; 10; 17; 24; 25; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_It6a_7 ()) [] "#;m4p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3p'4g0000p,3RNGp,1Sp,1Fp,2s1p,3FPIO5g001@S1!sI-g002BS11g002`S12Q!s%$g003ES13Q!s7'!s%-3Q13g003jS14O1O1S15O1S16!s2%7O1S18O1S19!s7%:O1!s$%S1;O3g004O!to>Q!tj'g005`S1<g006=S1=!tz&6ZS1>Q11!tX$!tM&?!s6$3!s6+@O2S1AO2S1B!sP'!s%M3!s%I!ui$CO1S1DO1S1E!u['!s$/S1F!s=7!sE,G!s,%HO2S1I!ty$:O1S1J!vE$77!vEGp,1F!u[7!x$%!v/&KO1S1LO1S1MO1S1NO1S1O!sA%P!t:$8G!t:GQ1<Q!wO$FQ!v}%QQ1HO2!tM$!t#$R!ss$9X!u/I2s1!sa$9O1S1S!sa$:i!tVI!xCS!v%,TO1S1UO1S1VO1S1WO1S1XO1S1Y!sF%Z!wh1[O1S1\O1S1]g00<9S1^!tLO3!s+'3!s2'!s>+!t^&_O1S1`O1S1aO1!s$GQ1]O2!vK$<V!w{M!y9=2!th4!s+%!vG$bO1S1c!tG%S1d!s,%e!tc5S1f!y%&g!y%,!sw+!z=$hO1S1iO1S1jO1!u6$=gS1kg00?BS1lQ!s%'g00?`S1mg00@CS1nQ!we%oO1S1pg00@aS1qQ1mQ1nQ1U!tK%rO1S1spB1000S1tg00ACS1uQ!s%&lg00BQ!sW$!tY$vQ1pO2S1wg00C=S1xp,3spb!v^&2pb!vp%2log00DMS1yp,5codes!z8X\!vN5!vZ1zO1S1{O1O2S1|!x8%3ctyf0O9g00DjS1}Q!ur$EDS1~f1g00FES20Q1v!#5P&_O1S21O1S22g00FhS23g00GDS24Q1vQ22O2dO3O2g00GgS25f:O1O3Q!t#$Q1~f2Q!su,6O1S26Q23Q!sc&6!sc&Q!s^53!s^-CO1S27!s^-7!s^3g00HkS28g00IFS29!s]$4O1f=O2Q29f=!sZ$O2!t-,5!t--`O1S2:!t--:!t-,!#4I&2pb!zG%2;!zG$O1S2<!u#/6!sw-hO1S2=!sw-=!sw0p,1SQ1PO2S2>O1S2?!u7$IbS2@fAf7!vk$K2S2Ap,2M0!yJ&!yS$F!#53+[O1S2Bf=f<f;f:!tu$!t#&!y`/!#3--LO1S2!vj$D!y=02EO2S2FQ1y!sb$TO1S2Gf>O2O2f9g00LDS2Hg00LaS2IQ2I!{^%MAS2JO2S2KQ1lO2S2Lg00M`S2Mp,1SfB!u<$O!u4&1FO2S2NO3O=Q28Q29g00P@S2Of?!sN$P^S2Pf?!~<1!s/+i!{>22QO2!s]$Q:!v@/lo!|\'!vM1p,4lensp,1BQ2Bf?f>f=f<Q1<Q!uk%2Gf@!uc$;Q2HQ2LQ!u9&DO2Q2NO3f1OBQ!yr$RNS2Rf?!w,%;O3!uB$!s7%FQ1PO3!s4&!wj$SO3!z1$!sJ%@!s[3@!s[0@!s[/g00SRS2SQ1wQ1wQ2SQ1tQ1t!tR%SlS2Tg00U4S2U!#@`'VHS2Vp,2fxf>!zG$o!vj1!s%8!sD-!y%'S2W!w31!w=/XQ23O3S2YfCg00WIS2ZO5Q!tF'1!tF4!zA2!s8-!t4?[!t4&\f0Q2ZO5S2]O4!ur%X\S2^!#6R;p,1FfGfFQ1~!u{&!}D%UO1S2_!s|&`O2!sF3cO1!sC&a!sC52Q2!tf$!sH&b!sH2@!s>&c!s>12G!s>&dO2f1O>!u5%YlS2ep!#EE$[<S2ffEfDfGfBf@fAO6f1!y3&@fHf1!yP&!~b<2Bf0fBfAf@!{00D!{0$?g00\SS2g!}5'fGfHg00]cS2hfGO1g00_;!#82&!s%P!#EP?!s$%S2iO1S2jg00`LS2k!#74'GO2O7O=Q1mQ1vO1S2lQ1}g00a\S2mg00b<S2nf0g00cCS2oQ2l!wP-_!wK&Q!s?35!s?;L!s?;3!y'&pO1S2q!wq&r!sM4aO1S2s!sE&t!sl7`O1S2u!y4+v!sJ42!#:\%wO1S2x!sM&y!sM4DO1S2z!sE&{g00ccS2|Q2lO1O3!s$1S2}O2g00dCS2~O3S30!#;{,f1O2S31Q1~f@f1O2O3!#@J$i201rpB1120O2!s$'i212m'pB0121O2i221R!s3$2O2f0Q2RfB!#4b2C!#4b/C!#4b-!sH&D!sH0D!sH,Q!#4}6Q2TQ!#4s&!#3N'BQ2YfG!~Y$Q!~Y&Q!~TCKfJQ1~fBQ!~>'BQ!~''BQ!}k'BQ!}]'BQ!}O-Q!}J%Q2ffIfHfKfFfDfE!}E0L!}EJFfEfD!}E0H!}E$CQ!}@-KfLQ2hfKO1Q2jQ!|+-K!|+&2lQ!xC+!x:%D!x:/!x53!x/'!x&1F!wO0G!wO,g00dc!#;}UHfGfFfE!uT0I!uT$D!#;}0M!#;}&:!#;}&f6S32Q2UfH!yg'!xC$!s:&!#@F$!#Pz$WO1S33O2S34Q33O4!sJ7!#9:$aO1S35O1O!{X$6!sT$!#<]&!s[%I!t;6IQ!t#1IQ!sa+!z_MGQ2YfL!z_QPfOQ1~fG!z_+G!z_+G!z_+G!z_+G!z_:NfMfPfKfIfJ!z_0Q!z_JKfJfI!x10M!x1$H!z_/PfQQ2hfP!z_4P!z_<I!z_R!wD%K!wh6L!wh2L!wh/!sK'M!sK2M!sK'!x3MKQ2YfP!x3QTfSQ1~fK!x3+K!x3+K!x3+K!x3+K!x3:RfQfTfOfMfN!x30U!x3JOfNfM!x30Q!x3$L!x3/TfUQ2hfT!x34T!x3<M!x3XO!wR2P!wR'g00gC!#3oQO9g00hVS37!y1'2g00ig!smTQ37!#5I'2fE!vqAS!wY$P!vq0T!vq$O!#510X!#51%O=!#5/$k:S38g00lA!t#5O4S39!tC$fT!xQ%1pg00mQS3:!w=$s!sC%0O1g00mjS3;Q1rO1S3<O3O1S3=Q!sO'fVf1O1Q!s?%!#=g&31x!wj$3!tY%nLS3>Q2UfT!#On<2u!#C-/2S3?Q1?g00oOS3@Q3@g00onS3AO1O1S3!#cj4c!s?%C!#Cm%3Dg010MS3EQ1lfRO2O7!u^$}Q1lg011_S3F!s@&Q3D!u{&l!{H$9Q2Of0O2S3GQ2Pf0Q3DO2O2S3H!sE+Q!s}%Tf1O3S3IO2Q2PQ3I!#]=$2!u}'41i!u}$!#3I$!ux&2FQ2GQ!uI$Q3BO1S3JO1S3KQ2Q!s|&Q!t{0Q!tv%QO2Q2Q!tv/!tl'!#Q$$S3L!tl3S!tl%M!tl&MQ1>Q1?Q!#:b$N!tw,!tr534!sO$!w'%VO1S3!sz+!tj7SO2Q3O!tj73O!tj%P!tj3U!tj%Q!tj&QQ2B!t_6g0131S3R!vX&>!vU'!s%%KO1S3SO1S3TO1S3UO1S3V!|70U!~~$5!t`$!sk%!#X{$3KfPO5g0143S3WQ2U!{|$fT!|`1Y!|`'4!#3q+!s$1!#7yLRQ2YfW!#7yP[fZQ1~fR!#7y'R!#7y'R!#7y'R!#7y'R!#7y9YfXf[fVfTfU!#7y/\!#7yIVf!}o%!vu,X!xC%XfS!#7|-[f\Q2hf[!#7|3[!#7|;T!#7|R8Q!#4f&V!#4f&Q!#4;-Y!#4;3!#46'!{C&WQ3?!{C&3D!zK'O2S3Y!{>5!s>$Z!~}/!~a5W!{/%[O2S3\!{2$[!~d0!|k3W!~_'!~O-T!|c7T!~O1!~=5V!tH%]!|Q&]Q!~2?W!~2,!~&+VO2S3^!tH5!s>$_!~0/!}v5X!tK%`O2S3a!tN$`!}y9!}/&W!}t$VQ3X!}E/W!}E+SO5Q!}@-W!}@1\!}@F!xz4Z!xzDX!xz1!v%1_!xf5!u`+!xO?X!xO1!ym1Z!xA5!yL+!x,?X!x,6W!yL7W!#710!x#5Y!x#%b!yL&b!w|@X!w|&!~[/Y!w7$!x3-X!x3+T!x31X!x31]!x3B!#6KLVQ2Yf[!#6KP_f^Q1~fV!#6K'V!#6K'V!#6K'V!#6K'V!#6K9]f\f_fZfXfY!#6K/`!#6KIZfYfX!vn0\O2O2S3cfW!#6K-_f`Q2hf_!#6K3_!#6K;X!#6KQ!|=2\!|=D[!#695YO2S3d!zF5!s>$e!#69@[!zI%fO2S3g!zL$f!|h@[!#695X!{k7X!#69BZ!tH%h!{k&h!}2@[!}26ZO2S3i!tH5!s>$j!}8A\!tK%kO2S3l!tN$k!};@[!#69&c!}+/[!}++W!}+1[!}+1`!}+D!u^'\!xM1!uT1j!#5d5!u3'!wz?\!wz1!y@1e!#5d5!xw'!wX?\!wX6[!xw7[!#5dB]!wR%m!xw&m!wO@\!#5d5!uq$!w^/\!w^+X!w^1\!w^1a!w^@!#5bLZQ2Yf_!#5bPcfbQ1~fZ!#5b'Z!#5b'Z!#5b'Z!#5b'Z!#5b9af`fcf^f\f]!#5b/d!#5bI^f]f\!vl0`O2O2S3nf[!#5b-cfdQ2hfc!#5b3c!#5b;\!#E/R!yn$^!#575\O2S3o!yq5]O2S3p!#57@_!yt%qO2S3r!yw$q!|;@_!|;1!tD6\!#50B^!tA%s!{7&s!|V@_!|V6^!|V7^O2S3t!|YA`!tH%uO2S3v!tK$u!|\@_!#5,&n!|M/_!|M+[!|M1_!|M1d!|MB!u6+t!#4g5!tm'!wR?`!#9c5]!v:2p!#4n5!xV'!w>?`!w>6_!w>7_!#4nBa!w;%w!x]&w!w8@`!#4n5a!vO$!wG-`!wG+\!wG1`!wG1e!wG>!#4lL^Q2Yfc!#4lPgffQ1~f^!#4l'^!#4l'^!#4l'^!#4l'^!#4l9efdfgfbf`fa!#4l/h!#4lIbfaf`!vj0dO2O2S3xf_!#4l-gfhQ2hfg!#4l3g!#4l;`!#CPR!yI-`O2S3y!#4F@c!yL%zO2S3{!yO$z!{r@c!{r6`!zn2y!#4F@b!tA%|!zg&|!|-@c!|-6b!|-7b!|-Cd!tE%}O2S3~!tH$}!|1@c!#4C&x!{z/c!{z+_!{z1c!{z1h!{z@!#40-!tZ'!w<?d!w<6a!u|7a!#8c6!xG+!w/?d!w/6c!t17c!w/Ce!w/$40!xN%40!w+@d!#475e!vE$!w;-d!w;+`!w;1d!w;1i!w;<!#45LbQ2Yfg!#45PkfjQ1~fb!#45'b!#45'b!#45'b!#45'b!#459ifhfkfffdfe!#45/l!#45Iffefd!vh0hO2O2S4!z\$!#45+kflQ2hfk!#453k!#45;d!#45R!#3r6f!y/%!ta$3!y2$2!{\@g!{\6d!zQ7d!{\7!t1+!{\?g!{\6f!t17f!{\Ch!uS%4!{\&4!{\@g!{\&41!{M/g!{M+c!{M1g!{M1l!{M>!uO'h!vZ6e!uO7eO!#DuAg!uO%5!uO&5!vn@h!vn6gO2S46!tH5g!vqCi!tH%7!tH&7!vq@h!#3O5iO!#3O1h!w$+d!w$1h!w$1m!w$:!#3MLfQ2Yfk!#3MPofnQ1~ff!#3M'f!#3M'f!#3M'f!#3M'f!#3M9mflfofjfhfi!#3M/p!#3MIjfifh!vf0lO!}j$8fg!#3M-ofpQ2hfo!#3M3o!#3M;h!#NJWj!{20!ya7h!{'Cj!ya%9!ya&9!{'@k!{'6j!|J7j!{$Cl!tE%:!tE&:!{$@k!~s'8!zq/k!zq+g!zq1k!zq1p!zq<!u&1i!vICk!u&%;!u&&;!vI@l!vI6k!vI7kO2S4<!vLAm!tH%=!tH&=!vL@l!~N6mO!~N2l!v[+h!v[1l!v[1q!v[8!~LMjQ2Yfo!~LQsfrQ1~fj!~L+j!~L+j!~L+j!~L+j!~L:qfpfsfnflfm!~L0t!~LJnfmfl!vd0pO!~L$>fk!~L/sftQ2hfs!~L4s!~L<l!#L&W4<!z^An!y<%?!y<&?!z^@o!z^6n!z^7n!~%Cp!tE%@!tE&@!z[@o!~%'>!zL/o!zL+k!zL1o!zL1t!zL:!v/:o!th%A!th&A!v/@p!v/6o!v/7o!v/Cq!tE%BO2S4C!tH$B!v2@p!}g6qO!}g2p!vA+l!vA1p!vA1u!vA6!}eMnQ2Yfs!}eQwfvQ1~fn!}e+n!}e+n!}e+n!}e+n!}e:uftfwfrfpfq!}e0x!}eJrfqfp!vb0tO!}e$Dfo!}e/wfxQ2hfw!}e4w!}e<p!#IZU!#H8$!xm'!z7?s!z76r!z77r!z7Ct!z7%E!{V&E!z4@s!}@'D!y}/s!y}+o!y}1s!y}1x!y}8!uI't!uI6s!uI7s!uICu!uI%F!uI&F!uI@t!|W6uO!|W2t!uX+p!uX1t!uX1y!uX4!|UMrQ2Yfw!|UQ{fzQ1~fr!|U+r!|U+r!|U+r!|U+r!|U:yfxf{fvftfu!|U0|!|UJvfuft!v`0x!|U%Gfs!|U/{f|Q2hf{!|U4{!|U<t!#FbWv!yb6u!yb7v!ybCx!yb%H!yb&H!yb@w!|,'G!yS/w!yS+s!yS1w!yS1|!yS6!t|1w!t|Cy!t|%!$A,%4I!t|@x!{`6y!{`3x!u3+t!u31x!u31}!u32!{^MvQ2Yf{!{^Pp+01@f~Q1~fv!{a+v!{a+v!{a+v!{a+v!{a:}f|!st%zfxfy!{d/p+01A!{gJzfyfx!vg0|!{g%Jfw!{g-!t8$!s~$Q2h!s3$!{p3!s;%!{s;x!#i5]y!yRC|!yR%K!yR&K!yR@{!{P'J!yC/{!yC+w!yC1{!yC0!ux$!yF4!te:}!te%L!te&L!te@|!{96}!{93|!tt+x!tt1|!tt4B!tt0!{:MzQ2Y!x9$!{=TDp+01CQ1~fz!{@+z!{@+z!{@+z!{@+z!{@9!u5$!w0$!s}$f~f|f}!{F3E!{FJ~f}f|!vt/!x1&O2S4Mf{!{I2!u:$E!{I&D!{I7D!{I<|!#AmU!yJ3!w@$!yM%N!yM&N!yM?!wp&!{7%M!yA-!s?$!yD+{!yD0!s[&!yG2E!yG2!so-A!zZ5!wj$!z]2!wy%!tB'|!tB4A!tB4F!tB-!zaM~!za&D!zaTHp+01GQ1~f~!za+~!za+~!za+~!za+~!za=!sx$E!s}+Cp!zp'B!zj3I!zjI!sl+!{c%!w53E!xt$!x&%!zs0!tM$I!zs&H!zs7H!zs;p!#8x&!#@6N!xZ'C!y,9D!y,6D!y,'!u6$!y04D!y04I!y00!sp-E!sp/A!sp4E!sp4J!sp+!yxL!uS&!y{$H!y{TLp+01K!v{&C!y~'!s3&a!s3/b!s3/c!s3/!z2;J!v:$!t4+!y-%p!|X$!z22M!z2M!sl$!{4%!x:3I!z2'D!z22!tM$M!z2&L!z27L!z2?E!z2[G!xm/C!xm4H!xm4M!xm,1kQ2@!ui%EO2!v7@p+01!t1$!w7,H!v:3L!v:'G!#D~01!t@&S4OO=!tn2L!sQ12!sQ+P!yu&9Q2Og0157S4Qf3O!sr$9Q!s2%!v|$3Q!%AW%4RO2O2S4Si252Fs!vc$5i262HM!s2$6i273H29!s3$7p+01NQ2@g016LS4Tp!}_%!u{D!uv-!ua%!u{2K!tS%!wb$F!uS0Q4T!uT+V!v#4KQ4VO4g017gS4WQ1?Q1@O2S4XQ2PQ2OQ1?O2S4Y!#;b%1!#_T%2O!%9J$4Z!yP%S4[!s/'\!sQ'!s_$]g018OS4^g018kS4_!t0%f1O3pB0000i282Ha!yx$8S4`Q4]Q4^!si'!t1$a!z[-8S4bQ!tu&!%/J$wO1S4cO1S4dO2S4eQ!tz+4d!tz,>Q1?!s7$S4f!#=X&S4g!s/'h!tE&!tm%4d!tm,!tg'i!tg0!sk,!td'jg019OS4!#m3%!u0%l!sU%!s9$O2Q4a!se&2;!se-!tO$mg01:@S4n!ww$3OO2S4o!sd'1S!z;%2O!s@$!zZ+;1S4p!sW-q!s|3rQ!sw$F!$g<$4s!sw+F!sw,!s@$t!uN'p!sU-u!su3v!su$2s1!sG&w!uU+s1O2S4xQ!so0!sO,y!sp3zf5g01;QS4{g01;kS4|g01<QS4}!yQ'O2Q4YeS4~O1S50Q4gf8Q!s3%1Q4[Q2|g01=2S52O1g01=^S53Q!s3&>>S54Q1l!s3%\S55!s3'?:S56g01?^S57!s;'@IS58g01@hS59Q59g01AHS5:g01AhS5;Q!sQ&Q58Q!sG$Q!sB$BLS5<!$n-$C7S5=Q1lQ2OO2S5>g01CZS5?Q!s<%1RO2S5@!|t$DAS5AO7Q!s}9Q!sx$Q5@Q!sc+4!sc$BO4Q5AO7O7g01Da!sb,:O2S5Cg01ECf0f2Q4{Q2mg01F5S5DO2S5EQ1}!s9&Uf0f2O2Q5DO3dg01GA!u&%f1O3O4S5Fi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;!#5~'!uX$Q29Q1R!t~$O2f0i2<7__arith!sT$<i2=7__sat23!s7$=i2>!s7&1!s7$>i2?!s7%16!s7$?i2@!s7&7!s7$@i2A!s7&8!s7$Ai2B!s7&9!s7$Bi2C!s{&0!s7$C!t%'D!s=&2!s7$D!tQ%!u8,4QQ4T!#84+!s3$!uB&S5Ge!~e$5!s+$6!s+$7!#7i$G`S5H!#7i[!#7T75H!#7T&5I!#7T55IO4Q4XQ4\Q4`Q4bQ4eQ4hQ4iQ4jQ4lQ4mQ4oQ4rQ4sQ4vQ4wQ4zQ!|O$Q!|H'!|6$Q!|>&Q!|9&Q!|4&Q56!zX9!zo@>!zo$!zd'S5J!sVBB!sV0O7Q5CQ5F!z6%!z&%!yy3!{n%K!we$!y|,!yq%!x;%!xX%!yP%!yE%!y:%!y/%!x|/!xq<5H!xq-5H!xq-L!xq<I;S5M!xqr!#Ab&S5N!xq7N!xq~!xqb>!xA&Q5J!xDG2OO2Q5K!x9wM!x9/M!x9-O!x96i2E1cn0112E0103010101f{fzf0!#IB%!s~&p+01N!t$,!s5&!t&&g01JVS5PQ!%Tv+!#?a$!sM%2S5QO2S5RQ29Q5!${\$S5Sg01K1S5TQ1?Q2O!sQ$!xL~1!x5Cg01KXS5U!#:[&?O2S5V!xE+!x@:4Y!x0gS5W!uq_p-0Q1l!uw3g01L?S5XQ1lf1O2S5YQ!#>P+L]S5Z!v-9!{kW!vQ%!xi%O2S5[Q5?g01MAS5\!sA$4O2S5]!#5~'^g01MdS5_!s{7f3O6S5`O7Q3;Q59!x%E!}8$!t',aO8!wv;i2F4__x1!{d$Fi2G4__p!s4%GS5b!vg'8!{0-f0O2S5c!#Ml$9!#>u$2S5d!#G-,F!s+$GS5ef0Q29p+01YQ27!#N[$Yp+01KO3!y<eO5Q!|<$!|9%27Q!yLwQ!y=,Q!y8R`!wnB]!#Cd+27O2!wv+fO7S5g!x[,f!x-=!w~%!wv%!ws+f1Q29f0!s{$S5hO2S5iQ29f1!s8&j!wq5!wn$!#V'-Y!wsu!#SW$5RQ5S!t'%EQ!%h-=Q!%fn-p+01FO9Q!#tr%p!#W[%G!%Q7&?!%Q/$5kO2Q25!sz%O!#Yt%!sW81Q1bO1S5l!s_&m!s_&2s1!s^C3!sa$O!%S8%5n!s`'!t@BR!sV&o!sV$g01NHS5p!t;B2C!t6+q!s^$Q3?O1S5r!tqAi!s\+sO!%g%'!%<B42C!%<8+Q1yQ1?!w@$O2O2O1S5t!u~Dh!u~-u!tn&4O1S5v!sa8t!wd'cty!uo:v!t~&|O1S5w!%hl,!tL5!%]l-5x!t%&1FO1!%c<$!s$/!#bFOJ!#bF%O!#bFSSp+01R!t{&J!#bF-J!#bF-J!#bF-J!#bF-J!#bF<Qp+01P!t4+Np!#a%'!#bF2T!#bFL!sl$M!sq$!#\52PO!#_2%K!#bF1!tM$T!#bF%S!#bF6S!#bF>L!#bFNp+01F!xq0IQ!~BDJQ!~+CJQ!}lCJQ!}^&Q!}Y9JQ!}F$!}>7JQ!}'$!|L7JQ!|4$!|+7J!|+EJ!|+%!{|4JQ!{dD!so1K!v?DK!v?DK!v?BK!v?=K!v?=K!v?=K!v?EK!v?:K!v?A!~{PN!~{&S!~{TWp+01V!ta&N!~{/N!~{/N!~{/N!~{/N!~{=Up+01T!t4+Rp!#32&Q!~{3X!~{M!sl$!#3}$!~{3TO!}S&O!~{2!tM$X!~{&W!~{7W!~{?P!$,jU!xT'M!{<DN!{<DN!{<BN!{<=N!{<=N!{<=N!{<EN!{<:N!{<C!sm1O!usDO!usBO!us=O!us=O!us=O!usEO!us:O!us?!~/PR!~/&W!~/T[p+01Z!t_&R!~//R!~//R!~//R!~//R!~/=!ta$X!t4+Vp!~>'U!~/3\!~/M!sl$!#31$!~/3X!~/'S!~/2!tM$\!~/&[!~/7[!~/?T!~/^Q!zpDR!zpBR!zp=R!zp=R!zp=R!zpER!zp:R!zpA!sk1S!uOBS!uO=S!uO=S!uO=S!uOES!uO:S!uO=!}?PV!}?&[!}?T_p+01^!t]&V!}?/V!}?/V!}?/V!}?/V!}?=]p+01\!t4+Zp!}N'Y!}?3`!}?M!sl$!~A%!}?3\!}?'W!}?2!tM$`!}?&_!}?7_!}??X!}?^U!zLBV!zL=V!zL=V!zL=V!zLEV!zL:V!zL?!si1W!u,=W!u,=W!u,=W!u,EW!u,:W!u,;!|QPZ!|Q&_!|QTcp+01b!t[&Z!|Q/Z!|Q/Z!|Q/Z!|Q/Z!|Q=ap+01`!t4+^p!|`']!|Q3d!|QM!sl$!}S%!|Q3`!|Q'[!|Q2!tM$d!|Q&c!|Q7c!|Q?\!|Q^Y!z&=Z!z&=Z!z&=Z!z&EZ!z&:Z!z&=!sg1[!th=[!th=[!thE[!th:[!th9!{jP^!{j&c!{jTgp+01f!tY&^!{j/^!{j/^!{j/^!{j/^!{j=ep+01d!t4+bp!{y'a!{j3h!{jM!sl$!|l%!{j3d!{j'_!{j2!tM$h!{j&g!{j7g!{j?`!{j^]!ye=^!ye=^!yeE^!ye:^!ye;!se1_!tK=_!tKE_!tK:_!tK7!{0Pb!{0&g!{0Tkp+01j!tW&b!{0/b!{0/b!{0/b!{0/b!{0=ip+01h!t4+!s:$!{?$e!{03l!{0M!|2-!{03h!{0'c!{02!tM$l!{0&k!{07k!{0?d!{0^a!yH=b!yHEb!yH:b!yH9!sc1c!t-Ec!t-:c!t-5!zNPf!zN&k!zNTop+01n!tU&f!zN/f!zN/f!zN/f!zN/f!zN=mp+0!$Y\$!t4$jp!z]'i!zN220!zNM!sl$!{P%!zN3l!zN'g!zN2o!t2$!zN&o!zN7o!zN?h!zN^e!y'Ef!y':f!y'7!sa1g!sa:g!sa3!ydPj!yd&o!ydS23p+02!y0'j!yd/j!yd/j!yd/j!yd/j!yd<21!x3$!t4'1np!ys'm!yd34!ydM!sl$!zf%!yd2!xR%p!|c%!yd/!u[%4!yd%23!yd623!yd?l!yd^i!x^:j!x^3g01OTS5yQ1l!$4L'24O2Q1l!xyPn!xy%23!xyT7p+026!tn&n!xy/n!xy/n!xy/n!xy/n!xy=5!uD$!t4+2!y0+1!xy,!v='!&[@%!#{^'!&wV$5!&R,%5{O2S5|Q25!$87$28O!#hn'!yTD!tG%!zV%!yT34O2O2S5}p!|V%!yW0!u'$8f2Q2jf!y?=!#5k$!y?Ki2H1z!s3$Hg01P2S5~g01PSS60g01Q[S61!$Zs$20g01RaS6!{B'H!y&$oQ1l!uS&!s1$!{I%o!sB$>!s/&!uY21!uY$63!sD&!v^%5O1Q2|Q1!&Ur/g01SeS64!s0$TlS65g01UoS66O4S67O3S68g01W3S69g01X;S6:g01YAg01ZIS6;!&8E0!s%eVO1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6V!$Y~$6WQ1H!z^'!&{c$6XO3S6YQ6:Q6;Q!s^%ZQ2!&q@'j!sL%[O3S6\O2S6]Q2oQ!xZ$[QS6^Q!sz%3@Q3AO1g01\YS6_Q2OO1O4S6`!sT+]aQ2~g01^iQ!sF&Q!sN-a!sN%Q69!tX$VQ2OQ2_O3S6bQ!tF%c!sH'^!sE&3VQ!wv%!uY%dO1S6eO4S6fQ2|Q60O1O3S6gO3S6hO3S6iO3S6jg01_[!~@$1;!zE%1SQ2>Q1<!zS&sO2S6k!s6+6[O2S6lp!$%_'!$8kHW!#5`%:O2S6m!$\5'p+02!%G`%!$\7&p+02<!|w%!$W{,6n!$\3-p+02=!$\536o!$]v0!st'=!st0!sP$p!$:M-f3!$XJ$6q!tc,>!tc5?!sm,S6rQ51Q4gf;!sa&sQ4[!$;-B!$A%V]!$@q$a6S6t!s7'!$A=$PO2S6uO3S6v!$;&&6w!stA6vQ5UQ!so3;O2S6xO3S6y!$P@C!w0$FQ!$@L&f0Q1<f0!t[&zO2S6{Q2PQ6z!s>&!t&$|!vW&12Ff0p,1SO!$W9$<i2I!$V6$3!t3%Ii2J!s7&!$W9$Ji2K!s7&!$;s$Ki2L!s7&!$G7$Li2M!s7&!s{%Mi2N!s7&!$W3$N!s_'O!s=&4!s7$Oi2P!s7&5!s7$Pi2Q!s7&!$Xo$Q!tQ'R!s=&!$Xd$R!ty%S6}!{`H6mQ6nQ6oQ!z21Q6qQ!y['Q!yTH!$A'D!xG2!}p%~O3S70!y8'71!xHF!xE+!sh$72O2S73!x-,2s1!x/'!v%%!vF%!w,%!s+$L!s+$M!s+$N!s>-O!s+$P!s+$Q!s\-!vq&!vn~!vnR!vh26[O2S74O3S75!w/61SO2S76O3S77!$O0A!w+/!w&%6[O2!|;&!sm$8!|9/!w1|O<g01aYS79!tW%g01b3S7:Q67Q6WO2S7;Q6X!th$Q!s<&ZO2S7<!y&&!'%v$!sD$<!v=&>!s4$!'%<%2O2eQ!#A/+!sg$]O4eQ5~Q60Q68Q6`Q6ig01c7!sK'!#9{%Q2>p+01T!x|q!$KMs!$P:BU!$P:,7?Q5`O7S7@!$KE+a!$KEHS7A!$P=,P!&Xm&7Bf1O2S7CQ!$P177Df0!#7H$!$Ex';O2Q4fO!'-i$lQ4qQ2OO3S7EO2S7F!#H9%HSO3S7G!tU$!~;~!~;f!$Y}aQ5UQ6x!$YmB!#>?%;!$_#1!v2n!u~/!v>/!v2P[!v2$gp-0!$Ssv!{fV6y!#@D$dLS7H!w7$VQ1nQ4cO1O3S7I!{~+JQ!$Z:94O6S7KO7O7S7L!|C+7J!|CIi2S4__p!#Na$S!v6-8f1!{}&6|!{t$f2O2O2S7M!#76%1!|7,!|e5!s+$Sf0Q7E!y1%p,1SO2!|J,4S7!xl%!y>s6}O:Q2SQ53!&g2$7OQ7O!#Sr&qQ7OO1S7Pg01doS7Q!#6O%1!$QZ%7:Q!#Q%$l!#Q%=5!#Q%A!vF&R!#Q%/6!#Q%6Q64O3Q65Q66O4S7SQ6WO2!':z%!#M,&O4g01eoQ7!#4|%T!#YL%lg01fQS7Uf0O1Q7:Q7S!#M''2O3O2i2T2bs!xF$T!#9Y5`!#9Y0aQ6hQ4{!uN$O!#5Q'!#:n%!s}'S7VQ7VO3!ss4a!ss1cQ6gQ!#Zv$2>!sn$!#<&%!vR$_O2S7WQ6k!#;_$6lf0!#V''H!#@gt1!$e^6gNS7X!|}$XQ1lf2O2f!#5o'O4S7!~dCg01glS7Z!~OV!#AG$!$e[$!'L&%2S7[Q76O3!$df/!#3?EQ7[!#KN+!~Y+!td\6v!#G6&!wj$\O3S7!#GU,7[Q6~O3!tmI!sX'74!uM%!#N9'O7!#4HBi2U4__x!y$%U!x2&!yY'f!&t?$S7^f0!yW&!%GM$2!y|,!sL%PO2S7_!uB&`Q1<f2Q2s!sP$!sp%2!#E$$7_!#RS1!#4r$U!#E+%!#4b$4HdSs!$be/!#4al!{~&OO2S7ag01hPQ2>O1S7bO6!uK,!}B&VO2S7c!uL$Q!#E2&!#E#%c!sj$!#E#7c!}W1!#X5'!}\02SQ!#6+-7PQ!#5w'2Q25!&Yp$VO4Q!#43+Q!#4-%!#5Y13!#5Y$dO3!~6&T!~>'g01i!ti,!%Ct$63Q63f\!tZ&63!x`$!t+%Rf0O3!~x~!~x2Q7!#LdO!#PT2EO2O3g01j;S7eQ!$q='2GO2Q7[O3O3S7fg01j^S7gQ7f!#LpG!{l0!v5%!{I%0!t?$!w;%!{h%S7hQ7hO3!{+2+02?!#<n%B!#Bxvp!wz$>Q1?!t[$_g01kES7i!#cI$7jO2S7kO2S7lO2g01keQ63Q7lg01lHS7m!#?M%2OQ63O2S7nQ2P!sH%O2S7o!#p4$!s<+!t6-!~9&pO2S7qO2S7r!t-$m3S7sQ7nQ7o!s+$rg01m\!s1$nQ4{p-0Q7n!wp&nBS7t!xz'PQ1lf!#^`$3!s4%!#<U$ngS7uQ2Pf1f0O2O1i2V1y!sM$V!sS%S7v!{'%!#<0%63O2Q7lQ7qg01oES7w!x,'!s%/>!t=/!s1:>!sS&!s~$g01okS7x!tg'20NS7yQ1>!tg&4O2i2W1m!sc$Wi2X1n!s1$X!vP$?!tk&1?O2Q7kQ7pQ!tf9y!tfFy!tf/Q!ta'Q7yQ1y!t\,!tW%!tR&!wv$!#?I&!x#$zQ7j!yE$212Q2J!tQ,7iQ7i!tI:2J!tC'if0O!#ms&3Q3VQ2_Q7zO<S7{OBOBO<O6!#3:ZWQ1?Q7pO2!%Bc+!s4$!#LT$7!%@-'S7|!s/%!%BU/7p!#eF2!#eC/7q!#e90!#e0%2Q4~O1Q7|f6!#dW$7}Q!#e:'A!#e:4BO2S7~!tX+80!#LI$f>!sd%8!$yH%!s%+!xY62oQ52g021WS82g022CS83!yq%2lS84!s1%3US85Q!#4v%S86g024>S87Q1lQ6?O2O3S88Q!s_$Q!s<&<O2S89!s:03SO2S8:!s4'AO2S8;!#q0&24gS8!s[$=!tc%Q82!sd'4!s+$6!t%'@O2O3!t$1BO2S8>Q!su%Q!sn%?!sn'!s/+!t$5!sw%=O2S8@!s:'9!s{'VO2!su-A!su4!s/+A!s~4!v'1!#I>&2S8B!tr$S8C!s~+D!s~=D!s/4!sJ>!tnG!snG=!sJ==!sJI!#<?$O3!s$a!#=#+XQ1l!s+0!#I$$5O2S8Ef3!#I',8Ff2!sD&4O2S8GO4f!sg'!sL&f6!sk06O2S8Hf6!sk,O4O4S8I!#^$z!#I#,S8!%?AA7[Q!%4j'2Q!%&|+8K!%0V-!tnn[Q5?!#K_&h!t>-L!#Vx:8O6S8M!t\E!#M=cTO2S8NQ6uO3S8O!tu-_O2S8P!#KWM8PQ76O3S8QQ5?Q8N!#KZ'S8R!u=w!t6%!#O9O!uF+O7S8S!tcxO!tcU!vH/T!tcw!x@&UO2S8UQ7g!#mP3!%+f-p!%+f&S8!#7N$!u@G!s}B3!s}0W!s}-O7S8X!}%x>Q5U!x_,S8Y!smX!y{%!#ab+8Z!}h;9O6S8[!#V+/!uEu!yA'S8\!uEYO!uE2]!uE;:O6S8^!uE^7?!s@<!#eF;;O6S8_!tC1!#8]\!#Oj&S8!%<[A7fQ5UQ!#gJ+oO3S8a!z`+O8!s$3!#PdFi2Y4__x!#Sh$Yi2Z4__x4!s4$Zi2[4__x!%J|$[i2\4__x!%K+$\!s+$G!s+$Si2]4__p!sj%]i2^4__p!sj%^!#EVB8Q5dQ2Pf1Q2QO2S8b!$@a%!%C2+6O2S8cf7!#Z},f4!#Zz$8df5!#Zj'5!'Pu$!$:0$8e!sS,6!#[u$8ff3!sS+3!#ng$6!sS%g!sS0P!sl%!t9,!sP-hQ79!#T1$f!tC&!#4,$!s:2!#3B$2S8i!#t8+9O2S8j!#so'f9!te$!#jw$=!#]&$8Q!sG2P!sG'?!sG'!sr%8O2S8k!sQ,8!#kP+fA!sQ+!$1O$<!sr%!#V$,:!uB%lO2S8mQ2PQ8!$At%!w:$XO1S8nO2S8oO!$2w1!s+P!#V~'!s+$Y!s+$Z!s+$[!s+$\!#m>-!s+$]!s+$^!#mJ$!#vx%u!#vx$8p!s7'y!s7&q!%Hd$2E!%D@$8r!s3$!$@P%!#`C$Fp+02Bp,1Sp!$@T&7p,4HdFs!#`]%!s,%Fp,3Hpbp,3Hs1p,2HF!#n`$!%D1$<i2_!$-R$4!$#D$_!#XD$!#Xb,!#Xz$!#Y4Yi2`!t,&!#v5$`!t3%O4O3O6O8Q7aQ7bO6!#`&>!#n{,7SQ6VO2!#a>$!#`;;!sO&e!ze%!}`$!#m86fO4eg025SS8s!#ao$O2O6!s$'g0264S8t!sY/!$;l%]Q6jO3O4S8ueQ8ug027;!s?$!t-'1Q7SO3!sU'f!s/'!$<U'!$=$'`!sy,!$<F'!s$'S8vf0O4Q!tQ+1Q7SQ8vO4S8weQ8wQ5PQ!$J^-mQ5mO2S8xQ2!%0r<mQ5oO2S8y!vs$HO1O3S8z!sL5!$H=$22!$H0$8{O2S8|Q!$I'$6!s\%}!s\<=!s\$O2S8~Q2?O3S90!tV6{O2S91!$I++7!$I+$S92Q4^O2S93O2S94O2S95O2fOQ5PQ8zQ95fG!s1$}Q94!$F}$5PQ90Q93p!$Sw$PQ!si$p!$Th$3!#Ld$O4!$Ld$!tS%!vC$!#ue+m!#ue=6Q!#ue17dQ!#uP-7!#uPD96Q6ZO2!wV1!wI%7:Q96Q6_!wR$S97!sL4|!sL-;Q6TO1S98!sL4~!sL-V!sD3!w'%!sj+3@Q6dO1S99O1S9:!sT&4^O!$K^'S9;eQ9;eg028IQ96!vA&o!+0h&29QS9<O2S9=g02:YS9>Q1lQ9<Q5lQ6ZO4Q2oQ9=Q!s=+1RQ97!s=522Q98!s=6=Q6V!s=55zQ9:O4Q2|Q9=!|809!yz$@eQ9@Q5PQ28Q4xQ2P!$EZ%!#8J'EO1S9AO2S9BO2S9C!#9?%8!#\u+7O2S9DQ2P!s3$!%wT$9EO2S9F!sQ/Q2>O2S9GQ2PQ2>Q!su%HO2S9I!sM05}O2S9JQ2PQ5}!sM&KO2S9L!sM0!$Qk+2S9MQ2P!s8,!u4&5lO2S9NO2S9!ta$P!|0&QO2S9RO2S9SO2Q5PQ4xQ9C!$GmP=O2S9TQ4YQ6r!#_R%9U!$GH2@!$GH39V!$GH8@O2S9W!#a80S9X!#nl280!#nl/7AQ!$3o1!$J]$!$3p&8qO2S9Y!#;B%3Hs1O3S9ZpB!#l^vWQ1?Q!y?%[!#dO+9!#c&+9B!#bu'9\!s/']!#dR/9A!vP5^!vP0!sk,!vC'_!x#Q?O2S9`!$Ln/@!#du4A!#@u2S9a!xL3B!tz5b!#fQ0~!tz3c!x?3!tR+C!tR5DO2S9d!vR,e!xj081Q9\!$3x~!$3xP77!#N]09fQ!$3E%9g!%f^I]!#L90nQ1E!#:x$h!#L>&!%afHB!$3z;78!{~$S9i!$3}%9j!#K-$!yl2!$3u28q!$3u&2s1O2!|^/4S9k!tR$!|^%!#D6-!|df!s+$!#D''Q5PQ9FQ9S!s/$DQ9E!{aH9TQ9UQ9VQ!#3VC5bQ5ef0Q!#G_&+027!$$ly!u/p!{j]!zZP!#[b$3O!#d4'!%i7O5i!z&%3O!z&7!%hx22EO2!wK~!wK$!yh&IQ9R!s/$GQ9H!w_~!w_O!$Hw-!#X~D!$2d+!wWO7C!#7N&_O2S9l!w[5Q!$HX6S9m!w%-!{f[9[Q9]Q9^Q!#:^I9`Q9aQ9bQ!#9:4!#8gr!$Cv,!#g&@vQ5UQ!#7Da7MQ2PQ7_!#7%?Q!$C\/!#6b~!#6b$LQ9Q!s/$JQ9K!{xt!#|mF!#{069O3Q!#xs+9n!sP&!s/~!s/J!#x'H!z@+!#vG[8JQ!#s_F!sd;LQ8[O7S9o!sgC!#rSD!#q8D!#ouD!#mS[8YQ8^!u}]\Q8_!#j9_!#iw8<O6S9p!t#-8`!#hLX!s+$Y!s+$Z!s+$[!s+$!#h+/!s+$]!s+$^i2a4__p!#h`$a!|nF8Q5df6!#e2%cf8O2S9qQ8eQ8gQ8hQ!#ev$8jf>!#eU&f@!s0&kfBO2Q8m!#cb7!s+G!#d-[!s+$af0Q7F!#OT,!+J#$!#OS&pO2Q9YQ8r!#T8%BQ2Q!#?'&!#d1n!&%0$!#D?r!#;W~!#;W'!#6vW@!#6v0r!#5P&!s/8!#5b0!#5JeMQ!$'aF!#5'g!#4?]!s@;ZQ!#w0$S9s!#4^\!s@;]Q!#vp$S9t!#4}]!#x8;9p!#wu0!#w-D!#AB,!#5L~0!~o$!#5DJf6Q8bO2Q!#5:$!#tY'7!#uI$!#tY/!s:'!#tY%Q!#sb'7O2S9u!#4$'f7!#tV,<!#SP$vQ28Q!sJ2!#tY'>!sJ%w!sx,6!#wz+<f6!#tY,@!#tY$P!#tS%7!#tS-8!sB$!#DX/!#6t~!#6t,EQ8pQ!#sf'HQ27!#x[$!#Z[$EO2S9x!s@$!#6h4E!#6h&5p+02:!#6h'!#6Z7!&8v$!#Ff~!#Ff-PQ4^!s/$MQ9O!#TA~!#TAN!#\k9aQ!&Cq0a!&><QQ3Gf1O2!$qe7!#T'$!#ge$F!&Ku%!s5,fg!#XRzW!#ht+y!#da+5l!#da+N!#a5+z!s/'{!#da/5l!#be4|!#da0N!#be2}!#<Puz!#bgv!#Z2B!&Xs0!#7PG!#bE5bO1!$7<+!&E&X!&R?$!#b'%N!#[#<!#nv'IO1!yz+IO1fj!yz0!~Y~O4!#x'3!#pa&g02;9S9~!#x,%n!#x,=7Q!#x,15}Q!#x,-8!#x,D:0Q6SO2S:1!{U%:!#e]$!#se0Q9~Q:0Q6TO2S:!#8g%:2!#_j$!sO8UO2S:3!sO&3!sx>dO2S:!'i3%:4!sO=99O2S:!'g3%:5!xL$O2!#xG0:6eQ:6eg02<=Q:0Q!#xB$2JQ1lO2S:7Q9>!$W0%6SQ9B!#wK$!s=0TQ3OO4S:8!s@4U!sW9d!s=899Q9N!#x;$:7O1S:9!wD,S::O2S:;eQ:;Q23Q4^eQ4^eg02=F!x`&o!x`>8Q!$tN@5!v^%!xr-9!xrDQ:!v{$<eQ:<Q5Pg02>OS:=!$'@%5!td%20!td>9!tdB6!td4:!zXF>Q9>g02?WS:?Q2mQ6\Q2~O4S:@O4S:AQ28Q!tt-!sU$Q!sP&Y!sP&BO4S:C!sP?b!sP&DO4S:E!sP?:Q!%F?$3!x4$FQ5!sY$GO4S:H!s^D33Q11Q1NO1S:IO3S:J!sf&KO4S:L!sfD11Q1!ya$MQ8nO3S:N!sf&!zn$P!sfG3CO1S:Q!sq$OO1S:RO3S:S!sn&TO4S:U!snD:RQ6[O3S:V!s^&WO4S:X!s^D8nQ:QO3S:Y!s^&ZO4S:[!#~I$:\O2S:]O2S:!s5$_O2S:`O2S:aO2S:b!#~]$!~m%6kO2S:cQ29Q6lQ8oO2S:d!#<7p!#jM~!#jM,!%?4+:e!#jPX1<f!%Jw%:fO2S:g!#;64Q!$#NxS:h!#~-LQ8nO2S:i!#B:+8n!#B:'!x0%!&[;%S:k!s/'l!#B=/8n!#B=3:m!#B=/8o!#B=1:n!$#T+AO2S:o!$#T/BO!#~$3CO2S:p!$#W1:q!$#W2D!tY5r!#Cp0d!tY3s!z/4x!tK3FO!%M++:tQ7}Q:k!$fs$Q!$fl,!zVY!#~:J!%Bt$!$K?'S:u!#mdX9jQ!#P`$!%RE$!xR&v!z\5!#OR$Q!#}R;P!zP-!#BSi!$Gc,7:Q:>!%Bo$:w!|V&xO2S:y!u5%Q:w!u6/zO2eg02@]S:{!s_$\O2eQ2mp-0g02AbS:|!#5I%:@O3g02B?S:}!#5j,g02CCS:~!sL-S;0O4Q!sv%;0O2n010!s#$20101eQ:AeQ5PQ:CQ:b!#5Z+!,O@$2>!'17$;1Q1HO2S;!%%3'Q;1!%EL$8oO2Q4k!sQ'Q9G!'1U+;1!{P1!$16P@!$pM$8!sc+!|21C!$p3?!|s0!sC$!$0]9D!}[5EO2S;3!sf'!#7]51!$~7@!#Lk9!s=:!#{;E!%/d'uO3S;4!|J&!#^HC!#8nE!#M3-!,V7&O3S;5!t24aO8O8!#_cY!$[<E!$iN+;6Q7K!#OJK!v?-!$_z+!zi$7O3S;8!#`5,!#`'KG!xU,9l!{4+f2O2S;9!{60!#]{'2O2!$Uv&!#;{$!%<5%!#]U2!#]70Gf0Q!%IG$Q;1f>!#[_$!%X1$!#<;q!s+$`g02C`S;:!~6,;!+c`&lQ1A!$Rz$;<O1S;=!s<&2>!~i$yQ1A!~,$Q4p!sd,>!%kA+S;?g02DAS;@!sF,AQ4Z!#5e+;!%`7%;!sE%!#:%';Bg02DhS;C!s`,DQ2P!t`&2S;E!w/&1A!sk&9Q;!%4_$!sk,Fg02EOS;G!sk,HQ;<!u=&;1!uS$!sS'Ig02F5S;J!sS,K!sS->Q2>!sS,LQ;1!s=&1lQ;:p,!'@#&Q!vE'!s9&!vG'2;!vG$!sO,S;M!vI,Q;@!si-!v@0!,#k%;M!v@0Q;C!tB/!v+/M!v+&M!v+0Q;G!sW/!uN'2;!u{-Q;J!sJ7;M!s<$!sL+2;!s<%!uq%Q!,_r%!uo+!s7$!um'1g!y6%!,`?&;N!uk0!sc+!ui0!'[[%;N!ui3!t:,!ug/N!ug&N!ug3!sU,!uA'1g!ue1!sH5;NQ1f!sH+1g!s:'!xT%!,hY%!xS-1F!uc-Q!xR&!,i$&;O!xQ2!sf'!ue0O!ue&O!xP5!t>+!uf/!'E}%;O!xO5!sV+!ug+Q!xN3!sI4;!'F3$!ui+Q!s;%!ui+S!uB&P!ul/S!ul-B!ul'!sP'Q!~b/R!uo%!sB'S!ur1!,-E%;Q!ur0S;T!uu%!s\'U!ux1Q!ux&Q!~O2V!u{%!s\'W!u~-B!~K0X!v%%!sO'Y!v+-Qp,1S!sP,ZQ1B!s>%Q1lf5Q4{Q4|Q!'Gq%!$dH$4ZeS;[O1S;\Q2!,18+!sD%S;]f=Q!sE%^!uo+f8O2S;_Q2Pf8!sO+`fE!sO$!sL,!$Jz$f@!sI&fM!sF2!'uL$fH!sF'U!sF2P!sF%P!tx+!#BJ,!#|a-9yQ9{Q9|Q9}!#Bb0oQ4rQ:iQ:lQ:mQ!#LJ-lO2!#LG/m!#Aj4nO2S;a!#Cu2!#C80o!#C8?!sq+oO2S;b!#CE<!#}wT!%0l%g02F[S;c!s1%GD!s-&eS;d!%Lv&;e!$6<%!s_%B!#~[&!%4-$_O2!%0P$;fO3S;gO!%1W';h!tC&;h!#~X-!%,]7!%+j$3O2f2Q!%,;?8Ef6Q8H!#f=%!%,%{!$|$%CO2S;i!#C~&!$6=G!s=8g02HCS;j!t]U;5Q7g!'A0+O6S;k!#D5H;4!$}1+!%Fx$;5Q5]O3S;lQ;i!#lb-!uJB!$&=f!$%8D!$$U[;6!xWX!#J`+x!%Rl$!$T,'!$%2O!%pz2XO2!su%!$y?+!$%E~!$%EQ!#5n%5O2S;mf6O2Q;<g02HgS;n!#8@&o!#9%&<f3!$$T$!#;1&f2O2f7!#=i,!$8R$9!$y?-5!$x=$6!#:@$8ff!#j9$9vQ!$%7$!$%[1!$%02!s>&!#SM'!#6:-!s+D!$$yr3!':{$Q2PfaQ1AO2fa!s<$!$$p+,1Sfbf@fgp+02c!$$l,!$$f;!#YFei2b!$u6%!%PK$bi2c!s7&!#vE$ci2d!s7&!%~l$di2e2H!$ud$ei2f2H!#Mh$fi2g3H1!s?%gi2h3H!'X%%hi2i3H2!sM%ii2j2r!t&%ji2k2q!s2%ki2l3H2!&#?$li2m3H2!&%0$mi2n3H2!&#p$n!sk'o3H2!t_%oi2p2r!u5%pi2q2q!s2%qi2r3H!'Zc%ri2s3H!'YK%si2t3H!'Zl%t!tr'u3H!'Z;%ui2v2r!sE%vi2w2q!s2%wi2x3H!'Zq%xi2y3H!'[7%yi2z3H!'[U%z!s+$gi2{2H!sw%{i2|2r!v+%|i2}2q!s2%}i2~2H!sv%~i302H!su$30i312H!st$!&'R%fi322H!ug$!&'S%0i331q!s7$3i342H!u_$34i352H!sI$35i362H!sg$!&'O%ei371H!s7$7!#_18WO2S;p!#Sd%!|R%Q;p!|S,O2e!#^'%6Y!#^{'Q!#^v+BO3Q!#^q/Q!#^l+BO3S;q!#^l+q!#^l5C!#^l$EQ:a!%]S0!#D;$9Q7W!#`[$;rO!%gz&!$Y%$;r!#mZe!$VQg!tUG!#D7-:oQ:qQ:rQ!#h44!#gnr!$VQJ!%g>$!#9n,!$VQZ9Q7`!#lH2!$VQI!#gat!%'4'!{^5VO2S;s!#Lr%!{^'s!#Ej%!{^1b!{^7D!{^>DO3S;t!{^,t!{^6E!{^%HQ:`!$xR%!#ux$!$sR&33O2S;u!tZ&!u8's!s>&vQ!'j[%2IDS;w!tU+25Q6kO1S;x!%,C$5!tY$y!#L,1!zby!z_Y!$DNS9fQ5`O7O7S;z!{B,!sR9:e!#B_O!vz%{O3S;|!{u1!$4LRQ7BQ28Q9i!%fG%;}!xP$g!#@3%!xM'~Q!%7=1!$4c-8q!$y50<!&&g-!|F~Q5PQ;vQ;y!$:Jq!y24!&-6N6~Q5?Q;{!#H5&!wS:Q;v!&--xg02JDS<1!$00+kQ3VQ!#|BI!#8K~!#8K=!#y;J!#L=%0Q7\O3S<2!#8Ye!#yF&Q:f!#6R+!#8a;!#yD~!#yD-Q7mg02KSS<3!%`V&Q3V!#8N%!'j6%2_O2S<4Q7t!$8%%<3Q7iQ29g02Km!s]+!sU'!%kK%!'e0&!%i-,!|M~!|MT!%[S$7\!|MC<4!|M'S<5!v^-!|PfO4S<6Q1p!#:i%6kg02LOS<7Q1of0O2S<8!#^E$<8Q1<Q6kQ7jO2S<9O2!&yq%f1g02M9S<:!sj+Q!se%1O2S<;O2S<<!sh$;Q<9O2S<=!#<$$!s<+!s~%2_O!$>|$<>Q7sQ<<Q<=!sJ3!%n`-_O1S<?O2S<@O2Q7uQ<<O1Q!%sn<7v!tP$;!y2&!tg%AQ<9Q<@!%qZ9<!%qZE<!sS&!%qZ5<!%qZ8S<BQ6kQ6k!%tv&kO2Q7jQ<?Q7{!%p`$f0O4Q<>!$#0PBO2S<CQ4YQ9e!#UP%<D!#b|2E!$0B3<E!#c#/!#~Q+!~d$8S<F!$#<;F!#dP4G!#<#+S<G!%~JQ!#a&l70Q!%g,-!sSB[Q5UQ<!%$T'!%Vqa]!tIT!&M|'O7S<H!#\@HQ!#[G-72!&nf$Pf1Q1<Q72!#6-%I!#E|+f1!+?\$Pf2Q7^!|w%J!#Y^4f0!}s&@!%1N%f>O3S<!#3R$!#=Tqi383Hx0pB2138O2i392HxpB0139!|l%O8!$NQ,!$2k-33O2S<L!#HU,!#HJ&Q!#HE0:xO1g02M`S<MQ1^Q33!&3c$1!#HT%!#Jp%!#JP0FO4!#Jx4G!#Jx=GO3S<N!#Jx'<N!#Jx5H!#Jx$LQ:_!#Jx%!|~&u!#LW&!#K$$:I!#LY'!sK&33!s;$S<O!uY8;uO1S<P!#Jx,<Q!#Jx~!#Jxa!#J=D!#l;E;|!|?&S<R!#JjO!vg%S!#fN2!#JgP!#JU$!x,&~O2S<T!#J`'!x,-!#B64Q!#JK~!#JK2<OQ<Q!#@|~!#@|R;{Q5?Q<S!#@|CO!#JKxQ!#JF,;uQ3V!$Ks~!$KsX<R!$KFR<T!y}6!%KYz!#Mj~!#Mj~!#Mj2;|!#Mj%U!#Mjn;~!#Mj~!#MjR!#IL-;uQ!#I=0;u!#I=%V!#I=,Q!#I8';u!#GE%W!#I-&VO2S<X!#I-%W!#Hb+;u!#I-,YQ7sQ<WQ<X!sJ3!#Hv$Z!#Hv%W!#HvH<AQ<VQ<Z!#Hk_<BQ;uQ;u!#H:%;u!#H:9Y!{DH<CQ<DQ<EQ!#G;4!#Fk~!#FkA!#^U$!#FkPU!#Fk4!#EPW1<f0!#Bm%[!#EZ/<[!#EZ%\O2O2Q!#EB6Q!#E,xp!#D~%!#Dx;!#=P$<L!#h0':w!#BU2!#BJ9<LO1Q!#Dx$:I!um$!#Dx@J!#Dx6K!#Dx=KO3S<]!#Dx+]!#Dx5L!#Dx$PQ:^!#Dx/!#Dp'MO2S<^!#E,08nO2S<_!#E00!$cJ$2S<`!ud9^O1S<a!#E0-b!#E0~!#E0~!#E0J!#D^2!vj$cO3S<d!#EI'!#i5P!w$%fO3S<g!#ELj!#EA$!tj$hO2S<i!#EV'!t<%j!#EY~!#EYM`Q<b!#EY~!#EYR<cQ5?Q<!&U%BQ<`!#EY~!#EY$<^!#EY~!#EY\!$iyS<i!#EY~!#EY~!#EY~!#EYA<d!#EY%k!#EYn<h!#EY~!#EY^<^!#EY1<^!#EY%l!#EY7<^!#EY%m!#EY&lO2S<n!#=5%m!#E5+<^!#EY,oQ7sQ<mQ<n!sJ3!#EY$p!#EY%m!#EYLlQ<p!#EYb<^Q<^!#hG&^!#EY9o!#EY~!#EY~!{5%!#EYSk!#EYn!#;S$q!#EY0q!#EY%r!#EY~!#EY]!#EQ%!u1$s!#Ed-!#=\$t!#Eg-!#C%9s!#Eg'8n!sp$!#Eg@N!#Eg6O!#Eg=OO3S<u!#Eg+u!#Eg5P!#Eg$UQ:]!#Eg8QO2S<v!#cn1RO2S<w!#Eg1Q!s>&x!ud9vO1S<y!#Eg-z!#Eg~!#Eg~!#EgZ!vj${O3S<!#d2+}!#d2P!w$$~O3S=0!#EgpQO2S=1O2S=!$I-&!xV&=3!#Eg~!#EgMxQ<z!#Eg~!#EgS!#dB$~!#EgCx!#Eg~!#Eg%v!#Eg~!#Eg\}!#EgR=2!#Eg~!#Eg~!#Eg~!#EgB!#dB%=4!#Egn=1!#Eg~!#Eg_v!#Eg2v!#Eg$=5!#Eg8v!#Eg$=6!#E,%=5O2S=7!#:Z$!s<+!so%!#Eg'=8Q7sQ=6Q=7!sJ3<?O2S=9!#Eg$=6!#EgK=5Q=9!#EgcvQ<v!#Eg&v!#Eg8=8!#Eg~!#Eg~!{5%!#EgR=4!#EgoQO2S=:!#Eg/=:!#Eg$=;!#Eg~!#Egd!u1$<!#dM/RO2S==!#Eg-!#C%8=<!#dP+R!sp$!#Eg@S!#Eg6T!#Eg=TO3S=>!#Eg'=>!#Eg5U!#Eg$XQ:\!#Eg/<wO2Q:d!#EE+R!'TY$=?!#EE8wO1S=@!#EE,=A!#EE~!#EE~!#EEJ=!%FJ'=BQ:u!#DA]=3O2S=CQ:v!#C}~!#C}G=?Q=A!#C}~!#C}S~Q5?Q74!#C}B=?!#C}~!#C}%w!#C}~!#C}[=B!#C}SC!#C}~!#C}~!#C}~!#C}A=!$P,%=D!#C}o3!#C}~!#C}_w!#C}2w!#C}%E!#C}8w!#C}%F!#C}&EO2S=G!#C}%F!#CY,w!#C},HQ7sQ=FQ=G!sJ3!#C}$I!#C}%F!#C}LEQ=I!#C}cwQ<w!#C}&w!#C}9H!#C}~!#C}~!{5%!#C}SD!#C}oRO2S=J!#C}0J!#C}%K!#C}~!#C}]==O2Q:z!{:&!#AC8==!#C_'6[!u]$!#C_@V!#C_6W!#C_=WO3S=L!#C_+L!#C_5X!#C_$[!%|V%!#C_+_!#F'$<v!#b-0!%c3$2S=M!#Cg8_O1S=N!#Cg-O!#Cg~!#Cg~!#CgJ<g!#Cg'P!#MYF!#aTf<jO2S=QQ29Q=1!#a@~!#a@L=MQ=O!#DA~!#DASf!wd$!$j%C=M!#DA~!#DA%_!#DA~!#DA\P!#DASQ!#a@~!#a@~!#a@~!#a@Bg!#DA%R!$$%oj!#DA~!#DA__!#DA2_!#DA%S!#DA8_!#DA%T!#DA&SO2S=U!#<,%T!#Cu,_!#DA,VQ7sQ=TQ=U!sJ3!#DA$W!#DA%T!#DALSQ=W!#DAc_Q<!'ZO&<_!#DA9V!#a@~!#a@~!{5%!#DASR!#DAn8nO2S=X!#DA0X!#DA%Y!#DA~!#DA]<t!#B0$=<!#B0,!#A}:t!#a&+Q!ue$!#DI@Y!#DI6Z!#DI=ZO3S=Z!#DI+Z!#DI5[!'/K0!s$'g02N@!s|/!&2j$!t#$O2S=[Q:@Q2oQ=[Q:B!s/'D!s/'G!s/'K!s/'O!s/'T!s/'W!s/'ZQ2|Q=[!&_`6S=\O4S=]eQ=]Q5~Q!07E$9<Q1lO2S=^Q2JO2S=_Q=_Q2IQ!s7$p-0f0!sM+p-0f1g02OIS=`!+X'%9>Q1pQ2JQ!+$e026!&1W=?!&1WA<!xZ%!&1W,@!&1WCf1O2!'jR$f!'hm$3:1si3;1kn200112V00012113:13;i3<1a!s?%3<!s?&2V12X!zP$<S=aQ9>!uy%Q9>!ut%!&1#$O4Q3VO4S=b!w9$_!sN7WQ1HO4!+&5+S=c!sS=VQ2O!s{+d!sN=Z!/q-%!sN$e!sN?:M!sN+f!sN@Q!sN+g!sN@R!sN+h!sN?8n!sN+i!zE$_O1S=jO3S=kO3S=lO3S=mO3S=nO3S=oO3S=pO3S=qg02PNS=r!yj%!yD%1S!%//%7jp+02>!$z;&jO2S=s!&:K$Q<5i3=4acc!%ET$=S=t!s@&!#@2A!%8%9!#GFB2Q5?!$u@-!#73@!#7&%73Q29Q<IQ78!#K;%!+D783=O:Q!|gD1!|g>:!|gB7!|g4;!&;@D=u!&$d$=v!$s}%!xR$O2S=weQ!s&'5~Q=_Q=aQ=cQ=pQ!x9'Q1IQ1JQ;2!%-['7i!{~+1S=xp+02A!xI&=xO2!x+&!#L4_!'b=%[!#L4B2!,sx,!%03&!#LF-3=!t\&;PQ;RQ;SQ;TQ;UQ;VQ;WQ;XQ;YQ!%go0Q;;Q;?Q;AQ;BQ;DQ;FQ;HQ;IQ;KQ!%sc2\Q;]Q;^Q;`!#@f/!#Az1!%cf2:!'l_0KO2S=y!s:1JO2S=z!s:&;c!s+$eQ8BO3S={Q;f!xT+8<!x{%5!'nh33TO2S=|!sj3=yO3S=}!sQ'>Q!%dF$!sq+!w{%O!%d<:8Gf2!'iv+f1Q8FO4S=~!#BOv!%cv/KO2S>0!#BZG>0Q5UQ!&%K'!%dHZQ!%cUJ!$:u%!tv%!&&u%2S>1Q6uO3!%cp57[O3Q>0!%cmM!v\]!'_E'!sSA8N!vQ~!vQ6>1!v6,;lQ8N!v'8!$hQV8Q!&0Q-;7O3S>2!uzH!s[%>2Q5[!+9:%t!sx'!&,~$J!'fc/!%dd`Q!#3&2!#GV%!'\;$Pf4!%rv&!%cz'8dQ!%cs'3!'\S%!%cs,;mQ2Pf5!s]3f6!s\,4!%dQ4!#Jy$4!&0R$>3!%dT%!s3$!']l'Q>4!%?g,1<Q>3!v&%!#_c-!s+5!#KF'!s+$!%cx/f0f5f<p,1Sf6f=f4f;f3fBO!v]%<i3>6__sat!s6$3>i3!-:}&!%0p$!,w'$e!s+$!-<a$|!s+$}!s+$~!sJ$!sP%1!sJ,!%]|&!s2$!%]q%!s+$5!s+$6!sz,!+cg$!#=^B=u!+Gd8O2S>5eQ!s&'!#<A+dQ=o!%\p/!t'7f0!#=0'!y=$H!#<s'p!+Yy'!#B,+BQ=sQ!#Ac`!+hfB!+Bn%!+hMQ6{!yP&6z!#ZJ$!+h7<!w2+!%YB&!w:B!']E1O2S>6eQ!s&'!w5,eQ=nQ!#Ec3!%&L$!#Ec&!v\d!#6~@!vY$!%2?'!#EkAU!#EkV29f0Q<[!#nq%\!#Er_=v!$sM%!vv+7eQ!s&'!vv,fQ=m!vv5!$gi$!vv~!vv4!$ol'!vvBk!vv]q!vv&r!vvc!$X\$!vv+8eQ!s&'!vv,gQ=l!vv6v!vv~!vv9!znI!$Hk$!vvX=:!#[W%;!vvdQ!vv09eQ!s&'!vv,hQ=k!vv6w!vv~!vv8=!#F9H!$/d$!vvYJ!vv&K!vvdR!vv0:eQ!s&'!vv,iQ=j!vv6_!zn~!zn9g!vvIR!vv]X!vv&Y!vvc!#cW$!vv+;eQ!s&'8s!vv%!'p@-!'pF'QYS><!s{&=u!#Z[%=bQ=qO3S>=O3S>>eQ>>Q4{Q53!#ZP$>?Q>=!+_>$>?g02R_S>@Q2Ug02SfS>AQ6QQ5DQ2oQ2mQ2~Q2|Q2mO1O3S>BQ2oQ1qQ9<O1g02U<S>C!+_z'1!sC-Q>CQ6e!#Vz%!s9%!#PG$S>Dg02VAS>EQ2XQ9?Q::g02WMS>!vx%!#XD5;!#XDA8!#XD3<!#XD6O2Q=\O5O7Q!v7%GdQ>Gg02Wmp,2fxQ2UQ!us%>BQ>D!ti%Q=\p!,<}$!tf6<!tfB9!tf4=!tf7S>HQ64!#Z,$Q2XQ20Q1o!s/$!0y$$oQ2XO2dO3S>I!ue$Q2Zg02Y8!w@$[O1S>JQ2oQ9<Q6;!#Y{$!s4,!#Z%&!s9-B!s40J!s40K!s40S!s4,_Q!&;`&1S>K!s<&98!sS-V!sS,Z!s/%g02ZAg02[IS>LQ6_!#JH'1S>MQ98O3S>N!sZ'V!sq,6?!sq+!t0/6!uP06!u=06C!ty/2O!sB0E!s40F!t',7!s=-H!sK0I!s40J!t':>M!sK-M!sY0N!s40!sY,9:!s='e!sy3|!|5%3!s$aS>OQ2og02\5S>Pg02];S>Q!&o{%3VQ>K!&y8$>PQ!s=%:R!s=$N!s=3QQ3V!'rd%!s=/MQ3Vg02^AQ33g02_IS>RQ>NQ>KO2O2!sT233!t&82s!s=$RQ6WQ9!-H|$2|Q>P!ut1S>SQ3@Q99!v[%!&|@11!1/IU!s%P{!+<p&!s$YS>TO1S>U!&}F'!&}}7!sF-!&}}-!s=79!#cT$ZO1!sB53A!v-&>T!tJ%V!sJ6!#ew%!sB8B!s=9J!s=9K!s=9S!s=9T!s=9U!s=9V!s=86<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9!vI96C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9!x:96!x:96L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=%!'-T-!s$c!t2$?Q6\!s/'Y!s/'b!s/&:F!s/'J!s/'N!s/'S!s/'V!s/'YQ2|Q:?!#4m2W!t<,!#~L$:?O2S>XQ!'$<$!t>%6\!uj%!s=0Y!s=&|Q>X!#k7%>W!sn&=_Q9<O2S>YQ9>!s4%Q=dQ6e!sn&!s=/c!,J{+!ss$Y!tq&9S>ZQ8v!#Dg%4{Q2Ig02`QS>[Q53!+54$2S>\Q9>Q!s9,Q!s[$O4S>]!#Dm%\g02aZ!#Ap+5D!#As%!#Cd,Q!#C_$>H!#B^%S>^Q!+6@&8Q>]O3dQ5Eg02b[S>_Q1m!+q|$mf1O1Q!+0#%mf2O1f1f0!+96'<7f3f2O2!s/%1O2O3S>`!#cC%!sI+!%mH$!s/$0!'Ky'mf3O1!sA$!&[4&>aQ>`!sB&4O1!t$$!sB&g02c9f2!tJ%f0n20!$+B&12!s-%0i3@2b!$-i$@i3A2b1!s2$ApB012XS>bQ!uM4>apB113@!s+$ApB1!sO$cf!#D$$YQ25Q2XO1S>d!+ht&X!,%?'<7!sK%!uO$Q1oQ>dO2O3dO!#c:$7f6f5f4f3f2Q5yQ>?Q>=!s+$!#JE&!#y\$4!#y\==Q!#FV@:!#FV3>O!#y\C>ef0O3i3B1l!v=$Bf1Q>@!yQ7^O7f0O6ON!,^x,8g02c]S>fQ>eg02dbQ>ZO1S>g!-mb'l!$2T%!12Q$2efg02fnQ9?g02h6O2Q>g!u,%~O3S>h!vk$pQ1~!y:%S>i!,[L%6f!,[L3!tM%i9S>j!$1[%9Q>eQ>ZO4!,`V924Q!#Hz$9!,`V%!/B{%0Q!+8+$!u;$j=!u;&kO2O1g02k?S>lQ>e!s_$g02lF!sG&mO!,aF$!/ET$!#f~%!uC$!v?,Q>f!xI&5!xI>>!xIB;!xI4?!xIFnQ!wO0!v|+!vs+7!vs8Q!vn+:Q>n!vn@5!,dF%:!vn:nQ!vd%Q>lQ>n!sy&!vU9!,efN27!tF&<!so$S>o!,eiN@!v^$!uy'!,ei,27!,ei,27!,ei,27!,ei,27!,ei<>p+02=!t4+;p+0!'Ve$:!,ei2!,eD-AO1O!,eDK!sz$:!t#$!y=3=O2O2S>pp!#QE$!,eD/!t^$AQ9WQ2jQ9W!,eF<9!}/%q!y-1O!'GH'!wu$!,kb1!{P17!{P>@!{P3>p!{>0A!{>Fr!{>=!u,3!{50<Q>r!{55>o!zv5r!zv/r!sb&!zv3!uj08!uj>A!~<B>!~<4B!u|FsQ>g!,rO'!u|-!x7+:!~<B=Q>s!~<@8!|t&=!~<1!+G2&>s!vD/s!sy&!vD1!~4P;!t>&!/Ze$S>t!~4ODp+02C!uq&;!~4/;!~4/;!~4/;!~4/;!~4=Bp+02A!t4+?p!~C'>!~4?E!~4O!sz$!#3D$!y53!&t>$>up!#5G$!~40!t^$EQ9d!~4$d!~4==!~4%v!~4N!{B+:!{B>C!{BB@!{B4D!{BDQ>gf3!{?51~f6f1O2Q!u<3!{<0@!u'&;!u'>D!#433u!tq0E!}5Fw!#3P5t!|2+4!|2'w!|2/w!to%!|24!u^47!u^$!x$%>!}}BA!ug&<!ug>E!wlBB!wl4F!uyFx!#3D?<!~+&A!#3D05!v8'x!v8/!$?7%!v80!#3BO?!t<&!/_F$S>y!#3BNHp+02G!w6&?!#3B-?!#3B-?!#3B-?!#3B-?!#3B<!'mN%!t4'Cp!#3Q&B!#3B>I!#3BN!sz$!#4R$!xG3E!#3B$zp!#6U$!#3B/!t^$I!&A5+HO2S>{Q2jQ>{!#3O<!/_`R!{@29!{@-@!{@BD!{@&?!{@>H!~%4z!{-0I!{-F|!~%6y!zo+8!zo'|!zo/|!to%!zo2!u3-E!u3&@!u3>I!}MBF!}M4J!uEF}!}M@@!|7&E!}M19!u\'}!u\/}!sP%!u\-!}KP!/bn%2!/bn$S>~!}KOLp+02!/bq%2!/bq-2!/bq-2!/bq-2!/bq-2!/bq<2J!wD$!t4+!|9%p!w8$!}K>M!}KO!x/%!t#$!xE3I!}K$?!sM$!/c&1!t^%M!}K,LO2S?1Q2jQ?1!}K=!/byR!zd+!#Vv&B!zd>K!zdBH!zd4L!#=yE!}$4~!zJ+<Q!+h$,2C!ti>L!ti3?0!tW0M!|=E?2!{W-?!t@$H!{W1!{B9D!{B&I!{B%?3!u5+=Q25!#xO$?4g02mIS?5Q!s%1!s_%;xg02nKS?6Q3VQ;!y'$7O3Q<PQ!s9$g02oHS?8Q>L!+Ot-MO3S?9O2S?:O3Q<a!sS'30OS?;Q33Q1<Q?9!#xh'!xu%3Q<y!sP%!v:&N!,`U$Q=@Q!so$=N!sE&!'6&+?<!u}+S?=!$ma+!v0-!un3!w}+D!w}>M!yhBJ!yh4N!x7F>Q>J!x7+>!w%%>S!x7DE!x7&J!#5g0>Q?4Q!x#8JQ;xQ!wo0Q!wj4NO3S??O2S?@!wj-Q!we,?!weCO!we-@!we&!wU,!~H%ef0O1Q?=Q>bQ!#c,'\Q?4!#b}&[O!#b}1\!#b}'?4!#b}/!#3X%!$$s%[!$$s,[O2dO3Q?4O3Q5yQ1pQ?4!sQ$!vm9G!vm&!1^z$S?A!vp+@f0!vo9L!voFPO3S?BO2S?C!vo9B!voCQ!vo-C!vo,S?!#Da$O4i3C1bpB013Cf1Q2\f0O6!u\;F!u\&K!yK1?!wE$!uZ7K!uZFOO3S?EO2S?F!uZ9E!uZCP!uZ-F!yK4g031WS?G!#=WLI!u]&N!u]&!#=TLR!w9$!#:=%I!#=T-I!#=T-I!#=T-I!#=T-I!#=T<P!vK$!t4+M!v~$p+02L!#=T>S!#=TN!sz$!#?h&!#4K0!1T8$?Hp!#3:$!#=T/!t^$S!#=T+RO2S?IQ2jQ?I!#=T<K!#=TLf@Q?G!w}DH!w}&M!z\1AQ!1|^'!x6L!ym%!tw&H!x6$S?J!s6,aO2S?K!s6,bO2S?L!s6,cO2S?M!s6,dO2S?NfA!xE6!x@$N!tC+!wD$J!v>$O6fA!xE/1~fAQ5{O2!xL,RO1O1S?O!xOK!xJ%!t1$!xO3N!xO%!y|$I!xO2!t:%!xO,QO2S?Q!xO$Q!xO41~fC!#L],J!xUEQ?DQ5P!#<O0!#6?,Q2\Q!#4]'!x/J!|;%!tQ&!1nY$S?R!s6,!x/$S!s6,!x/$T!s6,!x/$U!s6,!x/$Vf@O>S?W!x24!x,$M!tF+!w#$I!us$O6f@O3S?X!x50@!,-C$?Y!x8,Q!}^%S?Z!x8CQ?D!t3+!#IH$!x93M!x9%[p!z;%!x90!to$Q!x9,PO2S?\!x9$\O7S?]O=S?^!x?3B!x?-!1ow5S?_O2S?!w'$!vx$bO2f0Q5PQ?WQ?bQ!,37,f@Q5kO2S?c!-]m$!/Hz5f@!,3W$?d!,3W-S?e!sK3nO2S?f!sK%!sm%S?g!sK3oO2S?hQ!/$s'S?i!sI3qO2S?jQ5rO3S?k!sD3sO2S?lQ5tO3S?m!sD3uO2S?nQ5vO3S?o!sD3xO2S?p!-YQ,S?q!sJ28!xx$r!,59%P!sK%s!sK2!,56%6!,5l$?tO2S?u!sY&O!sY%v!sY9:!sY&wO2S?xQ2<O3S?y!sR3!x$$zQ?RO3S?{!sD3!xA$|Q?SO3S?}!sD3!|I$~Q?TO3S@0!sD3cO2S@1Q?UO3S@2!sA0dO2S@3Q?VO3S@4O2S@5O2S@6O2S@7O2S@8O2S@9O2S@:O2S@;O2S@<O2S@=O2S@>O2S@?O2S@@O2S@AO2!#C/%!}k'5kO2!s6$}Q1pf0!z-0!#A#%mQ?cf8Q5kQ4{!$J?$O2S@BO2O6!z|$eQ@A!s|3m!s|5!za&!s{&iQ?df8Q5mQ!sp-gQ@@!sp3n!sp6!tm0eQ?ff8Q5n!sp/iQ@?!sp3o!sp3!{S&!sn&aQ?hf8Q5o!sn/kQ@>!sn3q!sn15r!si+]Q?jf8Q5q!si/mQ@=!si3s!si2t!si+YQ?lf8Q5s!si/oQ@<!si3u!si2v!si+UQ?nf8Q5u!si/qQ@;!si3x!vy5!}7%!so&LQ?pf8Q5x!so/sQ@:!so28{!so4!#7S%!sp&p+02EQ?rf8Q8{!ss/vQ@9!ss2?t!ss7P!ss1DQ?uf8Q?t!ss/yQ@8!ss3w!ss2<!sl/AQ?xf8Q?w!sl/{Q@7!#L;&R!sb/?J!sb'Q4{!sE%O2Q?zf8Q2`!sh/}Q@6!sh'S!sh0K!sh3SO2Q?|f8Q2a!sh-@0Q@5!sh'T!sh0L!sh3TO2Q?~f8Q2b!sh/2Q@4!sh'U!sh0M!sh3UO2Q@1f8Q2c!sh+!s_%V!s_0N!s_3VO2Q@3f8Q2d!s_&!%;-4!s$/Q?We!v?$XQ?a!#;512{O2S@CQ25!$:[$!#;222rO2S@D!sF,S@E!sI3tO2S@F!sI/G!#8=87!#8=$@HO2S@I!yx&N!sY%J!sV0yO2S@KQ25Q?[O1S@LO3S@MO2S@NO2S@OO2g0321S@P!t23z!2N|,z!#S,$2leS@QO2S@R!#X]/G!#X]=P!#]\3[!#XK/Q!#XKD@Sg032OS@TQ>OQ@QO2O2O1!vE'f<Q@Q!'8h%p!vZ+2S@UO6!v%&!t}%!w]&!y1%!s6&!y6/!sI+!y;%S@VQ@UQ1~fA!xK$f0O6i3D1ApB213D!zc$EQ@OQ!vY5q!vY-q!vY-WO2S@X!vY&@SQ!uG&W!uG5WO1Q!u7/X!u7<!tt/r!tt%!to-GQ@N!to6s!to-s!to-YO2S@Z!to4Y!to5Y!to2Z!toHt!to4JQ@M!#5I1@H!#6>6O!#6>0CQ@If8Q@H!~P'!u[5x!u[-x!u[-[O2S@\!u[4[!u[&@Lf<Q@[!yh+@L!t-$!u^&\Q@L!uY/?PO1S@]!y^2?H!t|,!sm']O2!u|&y!u|/!#3b'!~G+@CQ25g033Sg034eQ2OQ!#PM,!#KF$!s;$i!-yV%PO1!sH&!#KY-<S@^!#Ul+!t%&D!t%%68Q!sC6F!sC%7K!sC7I!sC%8^!sC,!s@&KQ!$g8$!#Kb&g03:0!sL%!vp$O!/?H'eQ?!%h7$?ZQ?`!#=c2{O2S@_!vh/?O!xa/?Q?Yf8Q5!#<n/^Q?_g03;C!#MI8!#M4'oQ2LQ9>Q2KQ1lQ!,O[$2J!$\N$O4S@`!#\l'4S@a!sV<:R!sV&bQ?\O4S@c!sQ=Q!sQ&d!#Ob,4S@e!sX=M!sX&fQ1^Q?\!%,|+O4S@g!s^<33!s^&h!tc&i!sQ<2s!sQ$Q;!sy$jQ2!0Sc02QO!0Sc%!s$-S@kQ?]Q1k!#9O'!vr%!#WJ+f0O1O1S@lO3!#R2?!{'1!#\p%!#\[&!0Sc42OQ4PO4Q4S!$0}+L!#9a=U!#k@A!07^$@m!#9v'f4!#9s-S@n!#9v7Q>OfEO3!#s^+R!tZ&M!tZ>V!tZBS!tZ%o!tZ,!-{\/S@p!tZ:!#{D=!/n[%2S!#^X0G!#f6;S!#f6&S@q!#f9=WO3S@rO2S@sO3S@t!#f<5@r!#f<-S@uO2S@vO3S@w!#fE-f6!#=1$x!#fE$@s!#fE3!#XbA!u<7T!#hLEXO3S@yO2S@z!#hL7@y!#hL>f7!#hI+!sg$!u&&!vb$p!#g7,!xR1U!v&%{p!#A=&2LQ!#3b4@b!#ZE+XO2S@|O4S@}!sM4d!tW'4S@~!sD4fQ1^Q@|!#39+SA0O4SA1!sP4hQ!t0$A2!t`'!~d1f7!~a+SA!~f/=i3E3HmspB113Ei3F4Hinv!s4$Fi3G2HR!s2$Gi3H3Hmt!s3$HpB1125!s+$6!s+$7!vH&!#91$_!#3F$!0MI$1SA4!#3GE!#3B,p+02JQ!#cS&!0]'42NQ4VO4Q5G!#3G+K!}k>T!}kB!2A:$A!-\p&!0OE&!}l,A6!#3H;D!#3H-Q!#4|V@mQ!t-<!~t>M!~t&R!#tb$A7!~w+F!~w<R!|aFVO3SA8O2SA9!|a8A8!|a3SA:!|d/!0S/%SA;!|h%!sn$!#r33<aSA<!~Z,!#3V$A;O3SA=!#3J&SA>p!}<+p!#lB$!x$1T!x$%!|s$O!}8?WO2SA@O4SAA!}88!u'%4SAB!}99A@!}9/CO4SAD!}96!t1%E!}9-!#=r:O!#=r$AFQ2OO4SAG!sQ<:I!sQ&H!sQ&I!sQ<11Q35!%'A%SAJ!sV&K!sV<2_!sQ&L!sQ&M!0Pe$A!#>i%SAOO3SAPO3SAQO3SARO3SASO3Q8n!xt'Q<_Q?<Q!x;%A=!ww3!wb'ASQ:RQA@Q<wQ@s!sU&@w!sU<RQ:Q!}@+<vQA;!sZ't!sZ<QQ:MQACQ<^Q@v!sU'q!sU<PQ33QA@Q;u!t`+p!#8H0!sW2OQ2sQ;2Q6kQ?7f5!%r60oQ!'Zz-ZO2SAT!+?E/[O!'Ys3\O2SAUO!%J}/SAV!'[J2]!'[J3AW!+?K8]O2SAX!sw-!sS$Y!%sd2!tb+^!tb5_O2SAZ!si'SA[f7!-Li$A\Q4g!yO$!%57=!%H3?0Q7g!+l'+!%4ID1}!s]$2Q7!#np$!%4=9>i3I!%M`$!#N:$Ii3J!s6%!%Lo$Ji3K!s6%!$+f$Ki3L!s6%!%M'$L!s\'M!s<%!%M/$Mi3N!s6%8!s6$N!t:%SA]g03>CSA^Q;2Q;2!$-5%4pQ;!':/&O3SA_Q5EQ5E!y:6ATQAVQAWQ!w^5A[Q!w+%!%b2_7\Q5?Q6!&iZC29Q2_Q2s!%b$1>!v,%!vY%!vO%!vE/!v;%!v11`!u]~!u]<!%W]$6~Q7\!-lQ%!-?a,4!2Zp$AaO2SAb!v$F1<Q2!+$F%Aa!v0ecOC!v2Z!|o^;|Q7g!%NI-!|oI<[Q<[!|o@!uvUdQA^Q@rQA!#pE$!-^>$!%i7%A@O2SAe!tO,4pf0!|I$SAfQ4pQ@|!|W%3!tx$H!%iP&:!sk/@|O2SAg!sO$!+`|+8oQ2OO3SAhO1SAi!s<&!s]-!#5='YO2SAjO2SAkQ!%\$$8oQ1=QAk!%}V&4p!s3,O!#{w%Q;@!s;'Q:!-9M&2OQ4p!t38ZO2SAlO2SAm!uV&!+we%An!&=+/Q;CQ!sI&Q2P!u<&2SAo!t0$!s7$!t0:[O2SApO2SAq!t0&rO2Q29QArQ!+\92!sI&QAh!v6'=!w]0UO2SAs!tT&!+\Q/!s<'!s`+!t\1AXO2SA!'%t$QAt!s`+1=Q!s<'!sZ4!u8+^O2SAuO2SAv!sQ+;:QAZ!su&!x3+!sW'`O2SAw!w{1w!w{/w!w{7w!w{9!s{'aO2SAx!va&y!wk&y!wk5!sI%Q!w`3!sm'bO2SAz!sm&{!wP&{!wP5z!wP6!sj'cO2SA|!wM8|!wM6!s]'dO2SA}!sG&}!wJ0}!wJ0!sW'eO2SA~!sA'!+[^1!vm&:jeSB0O1SB1Q!+[^,!sD%SB2f=Q!sE%3Q28Q!+[T&!sE'4!+Yn8jO2SB5!#AR/k!#?n4lO2SB6!#AR1B7!#AR2m!#AR3B!+Yw9mO2SB9!#AR1B:!wE$!%tt2g03?YSB;!%sE%=}!,XO%!,Xk15Q1lQ>V!+Y6&B<!sV'|!%uZ2=y!%u5,>!#T,+Q8!&+o'52Q!t?,!%u~&={!-eW'!tJ'!t4+!%uV%UO2!%v?3:!+[3'=z!t>-!t<+!%uT+SB=!#9^'!%u5[!-_[H!&LH,SB>!%q0Z!+YxU8a!+Yx2B?!%qvT!%u-$8aQ>0O3Q7[O3SB@!sy'!%u1[a!%UTD!vX2A!vXZ!ujK!-|R%[Q>1O3SBB!ux68NO3!+\w$BC!ux6!uGB7g!+{^,BD!%sgs!-R[&!#45&EQAhQ!+Xk'B!0\$$lf4!#99'f6!+{-$SBG!#66'28Q;9!'|l$!sn'HQ!sb'!#:g,f6O2SBI!sr,7!-RH$SBJ!#7&+!t>%f5O3SBK!#5#-!s+2!%sR@8f?QB9f7f>f6f=f5fDO9SBL!#C/3?i3!/V$%1!+Q;$Oi3!/V$%1!+QX$!&@;$!%sa}i3Q2k!&4V$QQ@rg03@E!#hI/!&F^G!#9$']O2SBMQ4YQA!1>F&BN!#8X2`!#8X4O!#8X/Aw!#8K2P!#Rw;a!#:/'Az!#Rj'BQ!&V}l!&'{%!&1oF2O!#\j+!&W2y!wTGBMQBNQBOQ!vU5!v721!&S:V!#5w:^Q5fO7SBR!&%fC!#6IG!+F:'!&SgD!#3U&cQ5hO2SBS!#3c-33!#CY+!#MP'+02e!{E$O!/22y!wmSWQ1?Q2z!+u?,!s4%!#BJ,!s7$SBT!{L,U!#4e%!,D5-2z!+u<?!se,!|i%!y74UQ!/&V-!1G`+A!-Ci'!&f0g!y1;!0|aNB!-wK+BV!,ofK!#;{&!#;\$W!,_J3DO1!,_Jb2BO2SBX!vZ%!#9x,1O2SBY!wJ3!&[/%f!-;^-!#G3+!{7$ZO2QBZp+01JO!,_d:!&[OqO5SB[O6O3SB\!#^`~!#^`F!+Q}D!#^`$33!#[VcB]!#^`~!#^`@;{!#^`'!#^HJ33!#^HkB^!#^H~!#^H:<dQ7g!&%s-!#^HIqQ<q!#^HpB_QA^Q@uQAC!#^H%!#^80!#vW'f0!#vV-!#TE$4pQA!#^X%B`!#^M'!#_7%<QAe!$tf,Ba!s},AfQ!sV-!#^}+<QAg!sY,!#V&%!#YW'<QAk!sw/b!#YZ/Bb!#Uk&4p!s3,!#YZ-!s;&!#YZ3<QAm!s~/c!uH&!#8T%Bd!sr&!sp'CQ!sI&!#Y]3<QAq!sp/e!sp&f!#Y`$Bf!#Y`3!sI&!#Y`0<QAs!sm/!#a|%!#Yc0!s<'!#Yc/<QAt!s`/h!sJ%Bh!#Yf-!s<'!sZ,v!w;3!#]z$1^QAZ!#yN,Bi!wY3^QAw!sG/j!wY1j!wY/j!wY7j!wY9^QAx!s~/!#cY$SB!,vx%Bl!wY5k!wY9^QAz!sp/!#co%Bn!wY&n!wY5m!wY6^QA!$-c-Bo!wY8o!wY6^QA}!s`/p!wY&p!wY0p!wY0^QA~!sZ/q!sD+B1QB2QB3Q!#]S1B5QB7QB8Q!#[w4!#Y7O!#XF[!#TlIg03ARQ!#W`$5[!&Mm$!#WLM!#V[~!#:1,BB!#BK%!|Y-r!t{&!#VO5!#UzrBE!#Tx,^f!&I,-!#UX,!#UF/<QBI!}{-!#U3,!#U#ZQ!#Th6!s+$O!s+$!#TR~B!&I5'Q!#9v%BaO2g03B5QBa!#Ot~!#Otd!#Hb0!&5gV!z8+zO1SBsO2Q!&Q{'BWQBrO3SBt!#>x'!sq?BtQ!1R#+1!sw&u!-]u+!#PqM!#IN$8Q29QBs!z-$Y!|+/v!#7?%vQ!t-$!#Q/1QA~p+01G!#Q,x!$SN$rQ!#I/&w!#I/~!#I/F<c!#I/H:M!#F=dx!#I/~!#I/@<c!#I/S:M!#I/ly!#I/~!#I/;|Q7g!&H+-!#I/H=:Q=:!#I/qzQA^!1kq+!s-'!$1c&!s7'!#BR&!{z~!{zI!#R'I:Q!y0e{!{z~!{zC!#R'T:Q!{zm|!{z~!{z<=0Q7g!&M0-!{zJJQ=J!{zr}Q!#ZU~!#ZUH<!$:7I:R!x^e~!{P~!{PC~!{PUR!{PlC0!#8L~!#8L;gQ7g!&Qb-!{PJXQ=X!{PqC1QA^!$Ki'!s-'!$C1+!s7&!#8L&SC2!{}~!{}If!{}I8n!y3e3!{}~!{}Cf!{}T8n!{}m4OC!$biCA>!$a?-!$Op6!$a&1!$VR'!$V<'!$Us'!$Ub-4VO3SC5!$2[+O=epB013E!s+$F!s+$G!s+$H!|1$!2#401!$_B05HO1O1SC6!$_B^!2+q42N!2+q$5L!$_BY!$_,-5H!$_,/C7O!$_,~Q!t-<!$_,2!$^k;!$]`1!2'v$SC8!$]`;Q!$][4C8O3SC9!$]['C:!y]A!$]$:!tK$4SC;!yj?!s`2AF!#XZ'4SC<!sE4Jg03CAO4SC=!sB4Hg03DUO4SC>Q!$[G'C?O3SC@O3SCAO3SCBO3SCC!$[G<C9!uc;CC!$[GOCB!$[G%!yZ$<vQC8!$[GCCA!$[GOC@!$[GQC?!$[G1A]Q!$U?'A`QAcOCQAd!#BB+B]QB^OCQB_Q!#S|'BxQByOCQ!#Kf'!22f$!s-'!#Kf,!s7$!#Kf1B{QB|OCQ!#CP-B~QC0OCQC1Q!#:e'C3Q!#5BGC:!#5BZ!zVA5IO3SCD!#5BjM!#5B$E!#5B_N!#5B6NO4Q5O!#5Bf!%k>/SCF!#5B~mQ!t-<!#5B[M!#5B$G!#5BOGO3SCH!#5B+Ip!#5BXM!#4`$JQ!#5BML!#5B-!$i[3AJg03EhO4SCLQ!#5B6G<O4SCM!t7'G!%%W,SCNO3SCOO3SCPO3SCQO3SCR!#5M=H!un;CR!#5MPQ!#5M&M!#5M%G!#5MDP!#5MPO!#5MRN!#5MwM!#5M%M!#5M2M!#5M~!#5M%I!#5M[!za@5!yN$S!#5MY!2>_2p!&;&'fsfrf<f4f0O7Q2Lg03HOSCTQ2Lf0!{~5g03HfSC!%-S$!&e:&!#>e0g03J7SCV!sI3!|u5@hQ?Q!si6Hg03KHSCW!%3&&R!&jQ&!}<4LXSCX!sM@!%51%Q!#r$+!t`,!%&84d!%d-,!sq5b!t~8!$uJ'6[!%5A$2>O4SCY!sN<11Q18!$vJ%p,1FO4SCZQ2|Q2L!$S@%C[!xV-!s$-!/#J%!#4Z1!wU%S!'J,$!sK9FQ!wW%!sK6@j!s[:@hQ?I!sy=HQ!wg,SO2!sO=JQ!wi,!sO?!wp&I!wp/!ty2a!sa;d!%nT,!t-<b!uF6CY!s62Z!s6$;nO2!s$7Q!|$%2!yX=!$~X,SO2SC\O4SC]!z#<!$~Z$C^!zu9C!%=$0C_!|Q6!t0%`!|t-!%<P1!2dr&!s$1!1<r$!y`8!tb$f2O3g03MhSCa!sM9U!|2%LQ!#340!v2AUO2SCbO4SCc!v2<V!v2%d!v2:b!v21e!v27!t0$f!v2=V!v26SCgO3i3R1!#6V$R!%?f2L!%?f$!%?ZG!#8F,p+02OQ@op!%2|$!%?Z4S!%?Z4P!#C9=YQ!#C91!%-71VO2O2SChQ!%?C=I!#DV-V!tC&Q!tC>Z!tCBW!tC%iQ!%?+V!1{X%2W!%?+0K!%33;W!%33E[O3SCjO2SCk!%337Cj!#|3+!#>O%<yQ!%>f&!s[$!#Ez1!{M$!{n2!%;e$!{`?AUO4SCl!sI'!%<69AU!{;1m!{;6AUO4Q!%;g/3pB113E!s+$F!s+$Gp!%;K=U!{50K!%Ln$CnQ!%;KG!{3-p!{0$@mp+02M!%;K6R!%;K4O!ys>X!ys3@{!%9n<OfH!z{/U!|@WCh!%:vWQ!zf&V!%:v$C!&]@+J!zi<V!ziFZO3SCpO2SCq!zi9p!zi3SCr!%:3&!zl$q!%:f6NDSCs!#<$'QAMO3SCt!#;_8ApO4SCu!sK&v!#<Q81RO4SCw!sK&x!#=Y;Ap!{31y!sX&z!#?K8!tJ%{!sK&|!#@$-!s:&}!s:,AG!s:&~!s:-I!s:%D0!s:-K!s:&1!s:-M!s:&2!#>>-!s:$!#>?-!s7%!#>@$SD3O2SD4O2SD5O2SD6O2SD7O2SD8O2SD9O2SD:O2SD;O2SD<QCsQCvQD;!s/$xQD:!s/$zQD9!s/$|QD8!s/$}QD7!s/$~QD6QCsQD0QD5!s/$1QD!x,$^SD=QD2QD3Q4{!u6%!xj$D!$rC,!{'+79QCtQD<O2e!#4W7!%?+%!#4X2Cu!s/&!#h-'Cy!s/'{Q!#gx/3!#Y\TCnQ!#gkG!#3b;!#gk5R!#gk4!#3bR!#gS=!#3bg!#gSK!#3H;!~=%!#gC&!~=6!yQ$!~&$!}c;4RO4SD?!{X&@!sQ$!}7$!|p%!|b/C<!sL&A!sq6AJQ1fO4SDB!sK&C!sK7!1OO$!'8073Q1eO1SD!5:_/!s$$4SDE!s{&FQ!|r%GO2SDHO2SDIO2SDJO2SDKO2SDLO2SDMO2!|o'M!|9$@QDL!|o'K!|o'J!|o'I!sJ$AQDH!s/$CQDG!s/$FQD4Q!|T>!vt+!vU;!vG/C=!#3G2>!s7%D4!#J]4!}R:!#kV$!}R<!#d>'!}R0!#d0-!}RZE!}R`N!}R7!#c{2!}RT!#cc<!}Ri!#ccJ!}RCG!}R@!#:_%aQCKO3SDN!y5-u!s:&OQ!}n82OO4SDP!sK&Q!s_-y!s:&R!s:-{!s:&S!s:,@j!s:&T!sN-K!s:&UQ!~@91!}m73Q!}k9V!ss$Q!~eN!5@G-d!sy4!t#+W!t#2AG!s72CY!s73Z!s7%!#T^&SD!4l3$DYO2SDZO2SD[O2SD\O2SD]O2SD^!#3J$DOQD^!s/$QQD]!s/$RQD\!s/$SQD[!s/$TQDZQD=QDUQDY!#<s%CKO2O!#3<3!xP%!xB%!w{%!wm%!w_%!wQ%!wC/CL!u?3M!s7%!u6%!#3<HM!#3<@J!#3<6!#aw-3!#awa!&i_$fwfvf@f8f4O7f3!%zR$S2H!t&%S!0KF$!y@5!#]#&!#Vj'!sK,@j!s61C`!s61!z,/!#\q+TO2!so3!{H/!#\q+!sO6C_!tP2a!sF2^!s62]!s62Y!s62Z!s6$!#\3;!v->U!v-$3!v-2!#a18@h!#YN+TO2SD_!sa3!vI9U!ux$3!vIE!sO?!#Ia$D_!#`</!u-1a!sa;!#[/&!uc6!sK,bQ!uF5CY!s62Z!s6$!w/9!#]-%4QCg!#^,7!w9'V!tT$4O3Q!#^$2!sH'W!#^$A!#t&9p+02X!#50$!#`,&!#t+8!#]31X!#]36Da!$k<$!#]-4N!#]-MTp!%mW1!%mB&!#]-5U!#]-4R!#<\=[!#<\2!#[i1!#7?%b!#]->K!#=y-X!tC&S!tC>\!tCBY!tC%c!#]-WT!#UF%Y!#]-0M!#UC;Y!#UCE]O3SDdO2SDe!#UC7Dd!#]->!s[$!#]-AFQCV!#]-EuO4SD!#dQ'!#]-:u!#Ty/D!%~Q3@h!sp$!#]-_W!{50M!#]-$Dh!#]-H!#yR;!#]-5T!#]-4!#c{OCi!#]->J!z{/W!|@WDb!#]-WS!zf&X!#]-$Di!zi+L!zi<X!ziF\O3SDjO2SD!#dq8D!#dq3SDl!#]--Dk!#GC@AGO3SDm!#8L8AXO4SDn!sK&o!#8C,w!s:&p!#:5;AX!zu1q!sX&r!#<48!t9%s!sK&!#^a,@j!s:&u!s:,AG!s:&!#T#,AI!s:$!s7-K!s73M!s72CY!s73Z!s7%!#\g&w!vs%SDxO2SDyO2SDzO2SD!|'$|O2SD}O2SD~QCsQDoQD}!s/$pQD|!s/$rQD{!s/$tQDz!s/$uQDyQD=QDvQDx!#\A&GO2SE0!}r/!tb%DmQD~!#EQ6FQCV!#\;9Dn!s/&!#\;'Dq!s/'s!#\;cDh!#\;H!~o<!#\;5T!#\;4!~oS!#\;=!~oh!#\;K!~U<!}J%!#\;&!}JCC<O3SE!#I&,Dn!s:&!#F6,D?!s:&!z~-Dq!s:&4!s:-s!s:&5!|b0!s:%6!{b-<!s:&7!sb-B!s:$!s7-E!s72AM!s72CY!s73Z!s7%!#P,'E8!s,%9O2SE:O2SE;O2SE<O2SE=O2SE>!#P,$E2QE>!s/$3QE=!s/$4QE<!s/$5QE;!s/$6QE:QD=QE7QE9!#P,&<!#P,6!vn%!v`%!vR%!vD%!v6%!v$%!ur/C=!u?3>!s7%!u6%!s$1!}Z:!#\C8!}Z+!#\C'!}Z0!#\CaDh!#\CH!}Z=N!}Z7!#\C2!}ZT!#\C<!}Zi!#\CJ!}ZCG!}Z@!#;p$!#;Q-DP!#:&$E?!s@$r!s+$t!s+$!#:P,C!#:'$SE@!s`-V!s:&!#cQ,DW!s:&B!sh$vQDwO2SECO2SEDO2SEEO2SEFO2SEGO2SEHO2SEIO2SEJ!#YK%oQEJ!|%$?QE!#eT$rQE!#eT$tQE!#eT$uQEF!sJ$@QEE!s/$AQED!s/$BQEC!#:@&wQ!#:52O!|]+!v#/!uq;!uc/CL!#<Z2!#<|%EC!|]MM!|]AJ!|]7!#YdnEp+02DfyfxfBf:f6O7f5!&NS$!#Y^4@jf4!uf0f!s61!uR,!#Un-VO2!#Rg%!sO6!#Un-!sO6Ce!s61@a!sF2d!s62c!s62Y!s62Z!s6$!#U09!u_/5!t~8!#Xj-VO2SEKO4!sQ:!uz0W!uQ$5!uzE!sO?!#E[$EK!#Xj/5!v=2!sa:!#V7&WO1!t-=bQ!uF5CY!s62Z!s6$!v`7!#Wn%6QDa!#Xh,@jf6!#XS'@j!sj$!$7@DAjO4SE!$L63!u>+ZO1O4SEM!sG4!#Hw$j!#Hw/EN!sM4h!t0&!$Fv'!#X~4Z!#X~6EP!#X~:P!#X~M!#_z$p!#Y0'QCip!$-_$!#X~4W!#X~4T!#9?=]!#9?2!#Wa1ZO2O2SEQ!#X~>M!#:\-Z!tC&U!tC>^!tCB[!tC%R!#X~W!3%G%2[!#X~0O!#Q;;[!#Q;E_O3SESO2SET!#Q;7ES!#X~>!s[$!#X~7!$Jm'!{<9wO4SEU!sI'!#Xl6B!zU$V!zo7w!#X_aY!zn0O!#X_$EW!#X_H!zl-p!zi$Chp+02Q!#X_6V!#X_4!#_TODc!#X_>L!z\/Y!{yWEQ!#X_WU!zG&Z!#X_$EX!zJ+N!zJ<Z!zJF^O3SEYO2SEZ!zJ9Y!#X_3E[!#X_-!s^$!#N;=@jO3SE\!#8A8AZO4SE]!sK&^!#88,w!s:&_!#:&8BiO4SE`!sK&a!#;t8!t+%b!sK&c!#<Q-!s:&d!s:,AG!s:&e!s:-I!s:$!s7-K!s73M!s72CY!s73Z!s7%!#XR%EfO2SEg!vk%SEhO2SEiO2SEjO2SEkO2SElO2SEmQCsQE^QEl!s/$_QEk!s/$aQEj!s/$cQEiQD=QEdQEh!#Nh%@!sk$n!}\/Q79QE\QEm!#D4+!#3,4E!$NK&!#X4'E!#lL&Eb!#X4cEW!#X4H!~D<!#X45V!#X44!~DS!#X4=!~Dh!#X4K!~&<!|w%!#X4&!|w:!|i%!|J/D?!{0&!#Jk$!|'$!{d%!{V/C<!sL&!#bQ,DB!z{2DE!s7%!zo,qO2SErO2SEsO2SEtO2SEu!#V_%^QEu!s/$oQEt!zl's!zl'r!zl'qQ!za8!u<+!u-;!tx/C=!|u3>!tx1!s$/!{_F!#V9'!{_0D!{_eE!{_`N!{_7!#V92!{_TF!{_~EQ!#V9L!{_CG!{_SP!{9&vQ!{_?!#7j$SEw!s`-V!{_3W!s7+EeQ!#7[$x!{j'yO2SEzO2SE{O2SE|O2SE}!{j,}!s/$vQE|!{j'{!{j'z!{j'y!{jC!u9:!u'/CL!{j3!#:'%!tx'!{jSJ!{j7!#UFnGp+02Ff{fzfDf<f8O7f7!#UF:AEf6!#P87!#R:/XO2O4!sO;!#R:-!sO6AD!s61@a!s61D`!sV2A!s61CY!s62Z!s6$!#QT7!sk,2f7!uMEY!t|$7!uME!sO6A1!s61@a!so:!#R-'YO1!sk3@}!s61CY!s62Z!s6$!ub5!#Sf%8QEP!#T6,EOf8!$,c4@hQAl!$,\?!$7`'!u'5\!#T3$!#L5&!$7x-!sk&!#S\4\!#S\6F0!#S\:R!#S\MXp+02Wp!#Sf'QDc!#6:$!#S\5Y!#S\4V!#6b=_!#6b2!#R?1!5s]$F1!#S\>O!#8#-\!tC&W!tC>`!tCB]!tC%2!#S\WX!#L;%]!#S\0Q!#L8;]!#L8EaO3SF3O2SF4!#L87F3!#S\>!s[$!$,\@@hQAzO4SF5!ze3!#LA/!sI$6!sI'!#Sm7m!#eL'F5!#S\_[!zn0Q!#S\$F7!#S\H!zl-p!zi$Dbp!$kB$!#S\4X!#S\4!#Z2OER!#S\>N!z\/[!{yWF1!#S\WW!zG&\!#S\$F8!zJ+P!zJ<\!zJF`O3SF9O2SF:!zJ9!'uR3SF;!#S\-F:!#S\@!zS0xO4SF<O3SF=!#856b!sH&>Q!sK%?!#7m,w!s:&@!s_7fQBkO4SFA!sK&B!sK,F<!s:&!$XI,@j!s:&D!#:',G!s:&E!s:-I!s:$!s7-K!s73M!s72CY!s73Z!s7%!#S\%FFO2SFG!#9{&SFHO2SFIO2SFJO2SFKO2SFLQCsQF?QFK!s/$@QFJ!s/$BQFIQD=QFCQFH!#SP%F<O2SFM!}N,Q79QF=QFL!#B%+F<!~f3F>!s/&!#SN'F!$A=&F<!#SNcF7!#SNH!~6<!#SN5X!#SN4!~6S!#SN=!~6h!#SNK!}t<!|i%!#SN&!|i:!|J%!|'/D?!zz&N!s@$!{d$!{V%!{H/C!{p'!$Wc,DB!zm2DE!s7%!za/PO2SFQO2SFRO2SFS!#J_$F?QFS!s/$NQFR!z^'Q!z^'PQ!zS6!u-+!tx;!tj/C=!|Y3>!tj3!s$,!{QF!#S@'!{Q0D!{QeE!{Q`N!{Q7!#S@2!{QTF!{Q~F1!#S@L!{QCG!{QSP!{'&TQ!{Q?!#7N$SF!$ZT,DV!{Q3W!s7+FEQ!#7?$V!{\,WO2SFXO2SFYO2SFZ!{\,Z!s/$TQFY!{\'X!{\'W!{\A!u':F!$\K0!{\2!#9Y%!tj,!{\QJ!{\7!#S2nIp+02Hf}f|fFf>f:O7f9!#S2:!#PS8ZO2O4f8!#Ob7!#PS/!sO6EN!s61@a!sF2M!s62L!s61CY!s62Z!s6$!#P>5!u;B[!tj$9!u;E!sO?!#}/%l!$$K/9!uV2!sa:!#P~&[O1!t-=bQAl!sD3CY!s62Z!s6$!uy3!#RY%:QF0!$Z17!v'/\!u/$:!$Z55!sL/]O2!#S[?!$1W'!u[5^O1O4SF[!sP'!$1o,!sk&!#S[4^!#S[7\!#S[:T!#S[MZp+0!$O-%p+02WQERp!#x1$!#S[4[!#S[4X!#6}=a!#6}2!#R>1!/eZ$F]!#S[>Q!#8B-^!tC&Y!tC>b!tCB_!tC%^!#S[W!3y/%2_!#S[0S!#L7;_!#L7EcO3SF_O2SF`!#L78_!#S[?`!#S[C!zx+f!,6M%!zj1!|q0}O4SF!s@'!#S`8pO!%K%4h!s`$!#Sn_]!{%0S!#Sn%b!#SnH!{#-p!z|$E!$fh$!#Sn6Z!#Sn4!#ZDOF2!#Sn>P!zo/]!|4WF]!#SnWY!zZ&^!#Sn%c!z]+R!z]<^!z]FbO3SFdO2SF!$ap8F!$ap3SFf!#Sn/e!#Sn@AIO3SFg!#8B9|O4SFh!sK&i!#89,w!s:&j!#:'8BoO4SFk!sK&l!sK7h!t+&m!sK&n!#:J,j!s:&!$Ft,AG!s:&!#uz,AI!s:&q!s:-K!s:$!s7-M!s72CY!s73Z!s7%!#:W+SFrO2SFsO2SFtO2SFuO2SFvO2SFwO2SFxO2SFyQCsQFiQFx!s/$jQFw!s/$lQFv!s/$nQFu!s/$oQFt!s/$pQFsQD=QFqQFr!$Z+&I!$PK2!tj%FgQFy!$Ep6!#3V&Q4T!#3W6Fh!s/&!#TQ+k!s/'m!#TQdb!#TQH!~q<!#TQ5Z!#TQ4!~qS!#TQ=!~qh!#TQL!~W;!}L%!#TQ'!}LBDE!z_/Fh!s7$SF!%AC,D?!s:&{!sN-k!s:&!%AF,Fm!s:&}!|n0!s:%!%AF,C<!s:%G!%AF,DB!s:&!$[`-E!s:&!#rQ-M!u#2CY!s73Z!s7%!$Z2'G3O2SG4O2SG5O2SG6O2SG7O2SG8O2SG9O2SG:!#MQ%zQG:!s/${QG9!s/$|QG8!s/$}QG7!s/$~QG6QCsQG0QG5!s/$1QG4QD=QG2QG!%AC&DE!|z5!#GK0QC>!w@2!s71D?!sH3k!s73m!s72@j!s72C<!s73=!s73>!s72AM!sH3Y!s73Z!s7%!%#f:!#3P?5H!#3P?!#XP+!#3P-!#XPbb!#XPH!#3P<N!#3P6!#XP2!#3PS!#XP<!#3Ph!#XPK!#3PAG!#3PIW!#3P2WO3SG;!{9-P!s:&<!{<0!s:%=!{?0!s:%>!{B0!s:%!#k9-K!s:&!$\h0!s:%!$\h0!s:%!#k<,AG!u#2CY!s73Z!s7%!#3P+CO2SGDO2SGEO2SGFO2SGGO2SGHO2SGIO2SG!$]A%G;QGJ!s/$<QGI!s/$=QGH!s/$>QGG!s/$?QGF!s/$@QGE!s/$AQGDQD=QGBQGC!#3P&W!#3PDM!#3P2!s70DP!sH3k!s73m!s72@j!s72CK!s73L!s73M!s72AG!sH3Y!s73Z!s7%!#3PXM!#3P@J!#3P6!#\Dn!+&5'1@f~fHf@f<O7f;!#\GD!#Ya-!#W,+!v4,y!s61@a!s61E~!sV2u!s62Y!s62Z!s6$!#X{3!thB]!th$;!sp0m!s61@a!s61!#XS4]O1!sk4l!s62Y!s62Z!s6$!t}1!#Yv%<QF\!#Zx7!u//^!u/$<!#Zx5!sL/_!#ZxAE!%o{<`O1O4SG!&&W&!$7I-!sk&!#Zx4`!#Zx6GL!#Zx:V!#ZxM\p+02[p!#[&'QF!#8}%!#Zx5]!#Zx4Z!#9M=c!#9M2!#Y[1!6mP$GM!#Zx>S!#:j-`!tC&[!tC>d!tCBa!tC%N!#ZxW\!#SD%a!#Zx0U!#SA;a!#SAEeO3SGOO2SGP!#SA7GO!#Zx>!s[$!#ZxA!zx'!#ZxD!$he'fO2SGQO4SGR!sV'!%6D9G!&#d6!#SE-GQ!#[:a_!{C0U!#[:$GS!#[:H!{A-p!{>$F!w;$W!#[:6\!#[:4!#a{OF^!#[:>R!{1/_!|NWGM!#[:W[!zt&`!#[:$GT!zw+T!zw<`!zwFdO3SGUO2SGV!zw9U!#[:3GW!#[:-!s^$!#[:>KO3SGX!#8q6bQA~O4SGY!sK&Z!#8Q,w!s:&[!s_7fQBqO4SG\!sK&]!sK7h!t+&^!sK&!$]R,@j!s:&`!s:,AG!s:&!$]U,AI!s:&b!s:-K!s:&!$]X,AM!s:$!#:p-!s73Z!s7%!#Dx+dO2SGeO2SG!}]$gO2SGhO2SGiO2SGjO2SGkO2SGlQCsQGZQGk!s/$[QGj!s/$]QGi!s/$_QGh!s/$`QGg!s/$aQGf!s/$bQGeQD=QGcQGd!#[I&K!#D{:GXQGl!#BO6!#4%&!#[K9G!&2g&!#[K'G\!s/'^!#[KcGS!#[KH!#3&;!#[K5\!#[K4!#3&R!#[K=!#3&g!#[KK!~h<!}]%!#[K&!}]CDB!zm/GY!s7$SG!%A1,D?!s:&!#dk,G\!s:&!#dk,G^!s:&p!}#0!s:%!#dk,C<!s:&!%A&,DB!s:&s!s:-E!tk2AM!s72CY!s73Z!s7%!#e;,GtO2SGuO2SGvO2SGwO2SGxO2SGyO2SGz!#Ns%mQGz!s/$nQGy!s/$oQGx!s/$pQGw!s/$qQGv!s/$rQGu!|m$sQGt!#Nj&B!#e88!w/+C=!w/2!s71D?!sH3\!s73^!s72@j!s72C<!s73=!s73>!s72AM!sH3!tg3CZ!s7%!#NhN!#3?'!#[:8!#3?'!#[:'!#3?/!#[:aGS!#[:H!#3?<N!#3?6!#[:2!#3?S!#[:<!#3?h!#[:J!#3?BG!#3?IV!#3?2VO3SG!#gP,DP!s:&|!{<0!s:%}!{?0!s:%~!{B0!s:$H!#gP,CK!s:&!#gP-V!s:&!%D2-W!tk2AG!s72CY!s73Z!s7%!#3?,H3O2SH4O2SH5O2SH6O2SH7O2SH8O2SH9!#3?%{QH9!s/$|QH8!s/$}QH7!s/$~QH6QCsQH0QH5!s/$1QH4QD=QH2QH!#gU'V!#3?BL!#3?2!s70DP!sH3\!s73^!s72@j!s72CK!s73L!s73M!s72AG!sH3!tg3CZ!s7%!#3?XM!#3?@J!#3?6!#[%n!&^Q'!69#%fJfBf>O7f=!#[+:Dqf!$:z/@a!s61F[!s61Dn!s61CY!s62Z!s6$!#X\1!se,gf!#8\0a!s61!#Wc4_O1O4!sK1Df!s61CY!s62Zf!#8J2!#Y+%>QGL!$b9-`f>!#Ym'EV!sb$!#YT8!$=S'!to5bO1O4SH:!sP'!$=k,!sk&!#YT4b!#YT6H;!#YT:X!#YTM^p+02]p!#Y^'QF!s8$Z!#YT6_!#YT4\!#7g=e!#7g2!#X71bO2O2SH<!#YT>U!#9+-b!tC&]!tC>f!tCBc!tC%=!#YTW!4~k%2c!#YT0W!#Q[;c!#Q[EgO3SH>O2SH?!#Q[7H>!#YT>!s[$!$b'AfQ1^QBZ!%>&/H@!zr3!#Qq-BZ!#4F+!#YL&!sX+!#Q<-!sO$!#Y1^a!zx0W!#Y1$HA!#Y1H!zv-p!zs$F!s8$Y!#Y16^!#Y14!#`4OGN!#Y1>T!zf/a!|'WH<!#Y1W]!zQ&b!#Y1$HB!zT+V!zT<b!zTFfO3SHCO2SHD!zT9C!#Y13HE!#Y1-!s^$!$b5G!z]$!#`f'gO2SHF!zj1GO3SHH!#8E6bQHFO4SHIQ!sK%J!#7},w!s:&K!s:,HG!s:&L!ss7h!ss&M!sK&!&2V,@j!s:&!$X,,A!ss'P!s:-!tW%!s7-K!s73M!s72CY!s73Z!s7%!#:/$SHQO2SHR!#:;+SHSO2SHTO2SHUO2SHVQCsQHJQHU!s/$KQHTQD=QHLQHS!#B_%HGO2SHW!yv+79QHHQHV!#@-+HG!~o3H!+[V&!#XI'!sJ+HM!#XIcHA!#XIH!~B<!#XI5^!#XI4!~BS!#XI=!~Bh!#XIK!~$<!|u%!#XI&!|u:!|<%!{u/D?!zl&X!s@$!{g$!{H%!{:/C<!sL&Y!s`-B!z_2DE!s7%!zS1ZO2SH[O2SH\!#JU$HJQH\!s/$XQH[!zP'ZQ!zE4!tx+!tj;!t\/C=!|=3>!t\5!s$'!{CF!#TM'!{C0D!{CeE!{C`N!{C7!#TM2!{CTF!{C~H<!#TML!{CCG!{CSP!zu&]Q!{C?!#72$SH!%7/-V!{C3W!s7+HPQ!#6{$_!{N/`O2SHaO2SHb!{N,b!s/$]QHa!{N'`!{N?!tu:!tg/CL!{N3!#9/%!t\/!{NOJ!{N7!#P\n!,3:'!6l7%fLfDf@O7f?!%dW;af!$<%/GK!s61E]!s61CY!s62Zf!$<X2!t'0?!sS/!#NI4aO1O4!sK1EU!s61CY!s62Z!s6$!t@,!#Oh%@QH;!%`[-af@!%`[+!s+$!#P8:!$1G&!tm5d!#P8$!&px&!$1_-!sk&!#P84d!#P87d!#P8:Z!#P8M`p+02_p!#PB'QGN!#3&$!#P85a!#P84^!#3R=g!#3R2!#Ns1!7cJ$He!#P8>W!#4o-d!tC&_!tC>h!tCBe!tC%f!#P8W`!#He%e!#P80Y!#Hb;e!#HbEiO3SHgO2SHh!#Hb8g!#P8?h!#P8:!zK+!$&P@jO2SHiO4SH!%Bw'!$&P9Hi!#I60k!sM4hQ!sp%l!#PK_c!{30Y!#PK%m!#PKH!{1-p!{-$GMp!$f[$!#PK4`!#PK4!#W'OH=!#PK>V!zy/c!|>WHe!#PKW_!zd&d!#PK%n!zg+X!zg<d!zgFhO3SHoO2SHp!zg9o!#PK4q!#PK/p!zj5D=!#6['Q@aO3SH!&8^7!zo-iO2SHsO4SHt!sX&!%},-w!s:$!si7!{&%s!{&1v!si&w!sX7hQ!t6%x!sK&y!#9},j!s:&!$V1,AG!s:&!#m_,AI!t^2AK!s73M!s72CY!s73Z!s7%!#PH&|O2SH}O!#>k1SH~!%_k&aO2SI0!#@/%rQH!&9&,!~s5H!8kW$!#Ov-v!s/'x!#Ovdm!#OvH!}m<!#Ov5`!#Ov4!}mS!#Ov=!}mh!#OvL!}S;!|H%!#Ov'!|H9!|:%!{f/D?!zB%I1!s@$!{=$!zv%!zh/C<!sL&!#k[-B!z52DE!s7%!z%5Q!ys-!tN+!t@;!t2/C=!{A3>!t2;!zqH!#OL+!zq/D!zqeE!zq`N!zq7!#OL2!zqTF!zq~He!#OLM!zqBG!zqSP!zK&3Q!zq?!#66$SI!&@X-V!zq3W!s7+H{QH|O2SI5!z|I!tK:!t=/CL!z|3!#7a%!t25!z|IJ!z|7!#Nzn!&=_$p!7'M'fNfFfBO7fA!#Nz:H:f@!uY/F>!s61CY!s62Z!s6$!#MP,!sA+!#Li4cO1O4fA!t-06!s61CY!s62Z!s6$!t-'!#N-%BQHd!#NV,HcfB!%Z{5!tE'eO!&a`@G!'IL3!sa+f!&9V,!#}F-!sh&!#Nh4f!#Nh6I6!#Nh:\!#NhMbp+02ap!#Nr'QH=!~F%!#Nh5c!#Nh4`!~n>i!~n3!#MK1fO2O2SI7!#Nh>Y!#43-!tC'a!tC>j!tCBg!tC%8!#NhW!5o]%2g!#Nh0[!#G#;g!#G#EkO3SI9O2SI!%S[8I9!#Nh>I:!#Nh;~!zQ3!#w\/6!#w\4!#FT1B6!$R&A!sj$!#NR^e!zu0[!#NR$I;!#NRH!zs-p!zp$H<p!$Z5$!#NR4b!#NR4!#UEOHf!#NR>X!zc/e!|$WI7!#NRWa!zN&f!#NR$I<!zQ+Z!zQ<f!zQFjO3SI=O2SI>!zQ9=!#NR3I?!#NR-!s^$!#ww=CwO3SI!%Z<7!#NR,kO2SIAO4SIB!sX&!%Z5,Cw!s:&D!sl7!{#$IA!#NU/IE!sX$!sU7hQ!t6%F!sH2@j!s72AG!s73I!s73K!s73M!s72CY!s73Z!s7%!$8#6SIGO2SIHO2SIIQCsQICQIHQD=QIDQIG!&W2&w!$;:&Q79QI@QII!#>k+!#NA'!~g+I!'~a'!s/'I!&tS&IF!#N\cI;!#N\H!}w<!#N\5b!#N\4!}wS!#N\=!}wh!#N\K!}]<!|R%!#N\&!|RCD?O3SI!#o?,IB!s:&!$$S,D?!s:&!$$S,IE!s:&M!s:-F!s:&!$$V0!s:%!#xB0!s:%!$$V,D!tF%!s7-E!s72AM!s72CY!s73Z!s7%!$Zu'IQ!{l1RO2SI!%\;%IKQIS!{i$LQIR!$C}&?!{i0!v6$!v$%!ur%!ud%!uV%!uH%!u:/C=!t_3>!s7%!tV1!s$%!|g'!#P7'!|g5!sA+!|g0D!|geE!|g`N!|g7!#PR2!|gTF!|g~I7!#PRL!|gCG!|gJPO3SI!';Z,IB!s:&!%[g-P!s:&VQ!|g0!s:$WQ!|g0!s:$!$f7,@j!s:&!$$9-K!s:&!$f:,DV!s:$!s7-W!s72AG!s72CY!s73Z!s7%!|g,[!|g1\O2SI]!|g&UQI]!|g$VQI\!|g'P!|g0!v6$!v$%!ur%!ud%!uV%!uH%!u:/CL!t_3M!s7%!tV1!|g2J!|g=J!|g7!#R=nSp!&i$%!79u%fPfHfDO7fC!#R=:Fhf!$_,1!s62Zf!$_'-!s_-afC!s_2!s61Z!s6$!s_%!#Pw%DQI6!#Q\,GYfD!#Q\'GR!s\$!#QG8H!,k93!#QG'h!#QG,!#~1-!sh&!#QG4h!#QG7^!#QG:^!#QGMdp+02cp!#QQ'QHf!#3;$!#QG5e!#QG4b!#3c=k!#3c2!#P&1!8PF$I_!#QG>[!#5$-h!tC&c!tC>l!tCBi!tC%`!#QGWd!#Iw%i!#QG0]!#It;i!#ItEmO3SIaO2SIb!#It8a!#QG?bO!$JCCbQ;aO4SIc!zb3!s8,!#QJ9;a!#QJA;a!#QJag!zx0]!#QJ%d!#QJH!zv-p!zs$Hep!$R'$!#QJ4d!#QJ4!#X#OI8!#QJ>Z!zf/g!|'WI_!#QJWc!zQ&h!#QJ%e!zT+\!zT<h!zTFlO3SIfO2SIg!zT9f!#QJ4h!#QJ/gO!$JCIbQB9O4SIiO3SI!%X:,IiQ!s:%k!#7I,w!s:$!s7,!#Y;29!#Q:0l!si&!'4y7h!tG&n!sK&!$rk,@j!s:&!%XX-G!s:&!%XX-I!t^2AK!s73M!s72CY!s73Z!s7%!#xi%IrO2SIs!#=A0SItO2SIuQD=QIkQI!$qm&IiO2SIvO!#>m&jQIu!#=o+Ii!~P4!s8'!#QA+l!s/'n!#QAdd!#QAH!}n<!#QA5d!#QA4!}nS!#QA=!}nh!#QAL!}T;!|I%!#QA'!|I9!|&%!{t/D?!zP&w!s@$!{K$!{+%!zv/C<!sL&!'rw,DB!zC2DE!s7%!z75yO2!z4'yQ!z%0!t\+!tN;!t@/C=!{]3>!t@9O2!{#H!#OY+!{#/D!{#eE!{#`N!{#7!#OY2!{#TF!{#~I_!#OYM!{#BG!{#SP!zY&zQ!{#?!#6R$SI!$wC-V!{#3W!s7+IqQ!#6C$|!{23}!{2,}!{2;!tY:!tK/CL!{23!#83%!t@3!{2KJ!{27!#M|n!y5$Tp+!7`}&fRfJfFO7fE!#M|:C!#LX$!#:D,!s6$!#M3%!sM/!%bc1f!%bb&!#M0%FQI^!#MX,CYfF!#MX'CY!s+$!#MX9!#|R&!#MX4j!#MX-!#|g,!sh&!#MX4j!#MX7~!#MX:`!#MXMfp!,Za&!#Mb$QI8!}:%!#MX5g!#MX4d!}b>m!}b3!#L;1j!{<$J0!#MX>]!#3#-j!tC&e!tC>n!tCBk!tC%1!#MXW!6a0%2k!#MX0_!#F&;k!#F&EoO3SJ!tc$3!#F&7J2!#MX>!s[$!#MX7!+I`'!#wy7!#pF&30O2SJ4!#x-CJ4!#MbA!sj$!#Mb^i!{&0_!#Mb$J5!#MbH!{$-p!z}$I!$q{%!#Mb5f!#Mb4!#TBOI`!#Mb>\!zp/i!|5WJ0!#MbWe!z[&j!#Mb$J6!z^+^!z^<j!z^FnO3SJ7O2SJ8!z^97!#Mb3J9!#Mb-!s^$!#x->YO3SJ:!#7++!#UR/bO4SJ;!sK&!%hN,Cw!s:&!&T^7!#UV$!+Ha0J>!sX&?!sX7h!t9&@!sK&!%hU,@j!s:&!%hU0!s:%!#y\,AI!s:&!&Tk-K!s:&!&Tk-M!s:&F!#:$-!s:&G!#:+-!s:$Q;nO2SJHO2SJIO2SJJO2SJKO2SJLO2SJMO2SJNO2SJOO2SJPO2SJQO2SJRQCsQJ<QJQ!s/$=QJP!s/$?QJO!s/$AQJN!s/$BQJM!s/$CQJL!s/$DQJK!s/$EQJJ!s/$FQJIQD=QJGQJ!&U9&CY!x^%SO3SJT!~Z/!z|&79QJ:QJR!#f,,!#4E3J!+jv'!#O<&J>!s/'@!#O<cJ5!#O<H!#3H;!#O<5f!#O<4!#3HR!#O<=!#3Hg!#O<K!#3-;!}{%!#O<&!}{:!}m%!}N/D?!{/&U!s@$!|z$!|[%!|M/C<!sL&!#ox,DB!s:&!#ox,DE!s:&XQ!{]%YO2SJZO2SJ[O2SJ\O2SJ]O2SJ^O2SJ_!#nY$J<QJ_!s/$UQJ^!{Z']!{Z'\!{Z'[!s/$VQJZ!s/$WQJY!s/$XQJJQ!{6>!ui+!u[;!uM/C=!}|%!s7,!#46$!uG$!#H=:!|4>!#PI'!|40!#PIaJ5!#PIH!|4=N!|47!#PI2!|4T!#PI<!|4i!#PIJ!|4CG!|4SP!{>&`Q!|4?!#93&!%]t,DV!s:&!%]t,DW!s:&c!sh$CQ!#8v$dO2SJeO2SJfO2SJgO2SJhO2SJiO2SJjO2SJk!|?,k!s/$`QJj!|?'i!|?'h!|?'g!s/$aQJf!s/$bQJe!s/$cQJd!s/$CQJIQJ!#Ob/O!|J;!uq:!uc/CL!|J3!#<%$QJd!|JYJ!|J7!#Qan!&_4'!8RK%fTfLfHO7fG!#Qa;ZfF!#Q&&!s;/!%08$!#Pm%HQI~!#Q=-ZfH!#Q=+Z!s+$!#Q=8!#{R'!#Q=4l!#Q=,!#{g-!sh&!#Q=4l!+f07p!#Q:7b!#Q:Mhp+02gp!#QD'QI`!~'%!#Q:5i!#Q:4f!~S>o!~S3!#Ou1!9<e$Jl!#Q:>_!#3p-l!tC&g!tC=30!tCBmO2O!&~3Xh!#IZ%m!#Q70a!#IW;m!#IWD31O3SJmO2SJn!#IW8m!#Q7?n!#Q7;Z!zK3!#Q77!wG$o!#Q7Do!#Q7Bo!#Q7a!{#1a!#Q7%p!#Q7H!z}-!zz%I_p!$Q|$!#Q74h!#Q74!#WyOJ!&}?=Of^!zm/k!|2WJl!#Q7Wg!z[&l!#Q7%q!z^+`!z^<l!z^F0O3SJrO2SJs!z^9r!#Q74t!#Q7/s!#Q7AZO3SJ!$`^,!zf81O2SJvO4SJw!sX&!#m6-!s:'y!sl7!{#%v!#QD0z!sX&{!sX7hQ!t9%|!sK&!&H%0!s:%!+bI-G!s:%K!+bI-I!s:&!'=g-K!s:&!&H%0!s:%!#<U-Y!s:&!$ar-Z!s:&5!#QG$K6O2SK7O2SK8O2SK9O2SK:O2SK;O2SK<O2SK=O2SK>O2SK?O2SK@QCsQJxQK?!s/$yQK>!s/${QK=!s/$}QK<!s/$~QK;QCsQK0QK:!s/$1QK9!s/$2QK8!s/$3QK7!s/$4QK6QD=Q!th$!#QP&Z!$9?$SKAO3SKB!~u/!{?&79QJuQK@!#>x,!#4`3Jw!s/&!#QR+z!s/'|!#QRdp!#QRH!#3c;!#QR5h!#QR4!#3cR!#QR=!#3cg!#QRL!#3I:!~>%!#QR'!~>9!~0%!}\/D?!{%&C!s@$!}0$!|i%J!&Q^0!sL%!#Ze,DB!s:&!#Ze,DE!s:&FQ!{h%GO2SKHO2SKIO2SKJO2SKKO2SKLO2SK!+a\%JxQKM!zu$CQKL!{e'K!{e'J!{e'I!sJ$DQKH!s/$EQKG!s/$FQK8Q!{6>!ui+!u[;!uM/C=!u9$!s7->!s7%K!++?=!|4>!#QR+!|4/!#QRbp!#QRH!|4=N!|47!#QR2!|4T!#QR<!|4i!#QRK!|4BG!|4SP!{>&NQ!|4?!#9A&!'1&-V!s:&!$T_-W!s:&Q!z;$0Q!#9%$RO2SKSO2SKTO2SKUO2SKVO2SKWO2SKXO2SKY!|?,Y!{a$NQKX!|?'W!|?'V!|?'U!sJ$OQKT!s/$PQKS!s/$QQKRQ!#9A%7QKAO!|H4!|J6!uq:!uc/CL!|J3!#<7$QKR!|JYJ!|J7!#QRn!%{p$p!7<u'fVfNfJO7fI!#QR1;ng03O8!#Pb%I!u%3H!,A%4!#Pb&k!#zy-!%;d&Hl!sh'!#Pb4k!,7l9O2!t^,!0q-'10211000!s'$!sF/1!sFB!s8%!sF}11!tN~!tN~!tNE!s+$Rg03OWSKZ!x&$!xi1!,;~'!/TD$K[!sG4!+]E&!sG&\!x{-!s/%!/Sl3!'&i/QO2O4SK!&NU3!&O</!sK&!$zu'g!zr3!/V+'@cQ!,E]$SK_!z53Q@kO3eQ!u^/!uF+!u->!tj+!tN5!|0,`Q2m!-?U$P0Q2iQ2iO!#}o'Q2i!1~l,001O4Q!tlB?]!s5%O;!0#b$f:f1g03PMf1Q2}Q2}Q5Ef0O5O2i3T3Hr!x=%TpB0120!/kS0pB213E!s+$7i3U4__rc!s4$U!sZ$!#3u%!3q`$!z%-12!u$&!sF$7i3V3Hfr!s3$V!sSC!s+$G!sLG22!sL'0!sL-123!sL$213Ri3W5Haccs!s5$Wi3X4Hac!u8%Xi3Y4Hsok!s4$Yi3Z3Hfb!s3$Zi3[3Hv!s3%[i3\5Hpin!sk%\i3]4Hsc!t0%]i3^3Hs!sx%^!/aa%4O1g03QX!s2$!->>G!7?lk!-D~9!-fmGf!-<PH!-f8'5j!-f16B!ux%!-<&|!7^4Nm!#Vu%2!#^R%!0>|L6p+025!#[6$1m!7^4-m!7^4-m!7^4-m!7^4-m!0>|<4p!7b[&!t4$1p!7iP'!7d/2!0e\$2!09EF1p!7^z%1oQ7dp!5Ah$!03u/!t;$7!zb&6O!7cu56!7cu>o!0U8Nei3_3K2!~'%_i3`3K!#?j$3`!~8+0!#33:a3K24!s3$a!~?7!sS1b3K2!#h6$b!sSEc3K2!#>{$c!#4bDd3K2!11$$d!sSEe3K2!s3%e!tUEf3K19!s3$f!sSEg2K!sR%g!sREh2K!uU%h!sR=i3i3HK'pB213ii3j2P!-ze$j!s+$!#D]%i3k4_H1!t#%k!ss+!wy<l2Cn!s2$l!xMEm3_H!uH%m!vvEn3_H8!s3$n!uuEo3_H!z1%o!sSEp3_H!#FW$p!tUEq3_H!z~%q!t$Er3_H!z~%r!t$Es3_H!z~%s!sSEt3_H!xO%t!tUEu3_H!z~%u!sSEv3_H!s3%v!tUEw2_!y>$3w!y}?x3HM!y}%xi3y3Am!#</$yi3z3AmS!s3$z!tA%!ss2!yQ<{3Sh!#EM${!uI?213<i3|2Ms!sR$|i3}2M!#M'$}!t3E~2M!t2%~!sR?!t2$403HnxpB014!se$!#Mx&i413H1!wC$41i423H1!w}$42i432Hr!s2$3i443H1!ym$44i453H1!yM$45i463H1!y,$46i472HK!s2$7i484reg!uN$48i492bt!s2$9i4:2tb!s2$:i4;2wk!s2$;i4<3cn!sK%<!tl$Wi4=2!u+&=i4>2m!}q$4>i4?2m!s>%?i4@4roo!s^%@i4A2ty!s2$Ai4B4FpI!x;$4Bi4C3FpI!s3$Ci4D4Fps1!s4$Di4E4FpF!sO%Ei4F3FpF!s3$Fi4G4FpS!sA%Gi4H3Fp!y#$4Ho").
Qed.
End Walk.
End FXG.
