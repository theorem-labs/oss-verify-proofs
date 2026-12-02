(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay KRzUD.


Lemma rng_class_of_ust16 (RT : rt_sig) (Sg : rts RT) (s n : Z) :
  ((exists p k, In (p, k) (rt_live RT Sg) /\ p <= s /\ s + n <= p + k)
   \/ (exists f k, In (f, k) (rt_frames RT Sg) /\ f <= s /\ s + n <= f + fs_size k - 8)
   \/ (rt_sp0 RT Sg - STACK_WIN + 64 <= s /\ s + n <= USTACK_TOP - 16)
   \/ (0x10000 <= s /\ s + n <= SEGTOP_A))%Z -> rng_class RT Sg s n.
Proof.
  intros H. unfold rng_class.
  destruct H as [H | [H | [[H1 H2] | H]]].
  - left; exact H.
  - right; left; exact H.
  - right; right; left; split; [exact H1 | lia].
  - right; right; right; exact H.
Qed.

From Ltac2 Require Import Ltac2 Constr.


Ltac2 ust16 () : constr := constr:((USTACK_TOP - 16)%Z).

Ltac2 rec occurs (t : constr) (c : constr) : bool :=
  if Constr.equal c t then true else
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args => if occurs t f then true else Array.exist (fun a => occurs t a) args
  | Constr.Unsafe.Lambda b body => if occurs t (Binder.type b) then true else occurs t body
  | Constr.Unsafe.Prod b body => if occurs t (Binder.type b) then true else occurs t body
  | Constr.Unsafe.LetIn b v body =>
    if occurs t (Binder.type b) then true else if occurs t v then true else occurs t body
  | Constr.Unsafe.Cast x _ ty => if occurs t x then true else occurs t ty
  | _ => false
  end.

Ltac2 is_or_intro (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App h _ =>
    if Constr.equal h constr:(@or_introl) then true else Constr.equal h constr:(@or_intror)
  | _ => false
  end.


Ltac2 rec fix_rng (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args =>
    let f := fix_rng f in
    let args := Array.map fix_rng args in
    (if Constr.equal f constr:(@conj) then
       if Int.equal (Array.length args) 4 then
         match Constr.Unsafe.kind (Array.get args 1) with
         | Constr.Unsafe.App g gargs =>
           if Constr.equal g constr:(@rng_class) then
             if Int.equal (Array.length gargs) 4 then
               let pb := Array.get args 3 in
               if is_or_intro pb then
                 if occurs (ust16 ()) pb then
                   let w := Array.make 5 pb in
                   Array.set w 0 (Array.get gargs 0); Array.set w 1 (Array.get gargs 1);
                   Array.set w 2 (Array.get gargs 2); Array.set w 3 (Array.get gargs 3);
                   Array.set args 3 (Constr.Unsafe.make (Constr.Unsafe.App
                     constr:(@rng_class_of_ust16) w))
                 else ()
               else ()
             else ()
           else ()
         | _ => ()
         end
       else ()
     else ());
    Constr.Unsafe.make (Constr.Unsafe.App f args)
  | Constr.Unsafe.Lambda b body => Constr.Unsafe.make (Constr.Unsafe.Lambda (Binder.unsafe_make (Binder.name b) (Binder.relevance b) (fix_rng (Binder.type b))) (fix_rng body))
  | Constr.Unsafe.Prod b body => Constr.Unsafe.make (Constr.Unsafe.Prod (Binder.unsafe_make (Binder.name b) (Binder.relevance b) (fix_rng (Binder.type b))) (fix_rng body))
  | Constr.Unsafe.LetIn b v body => Constr.Unsafe.make (Constr.Unsafe.LetIn (Binder.unsafe_make (Binder.name b) (Binder.relevance b) (fix_rng (Binder.type b))) (fix_rng v) (fix_rng body))
  | Constr.Unsafe.Cast x k t => Constr.Unsafe.make (Constr.Unsafe.Cast (fix_rng x) k (fix_rng t))
  | Constr.Unsafe.Case ci (rt, rel) iv scr bl => Constr.Unsafe.make (Constr.Unsafe.Case ci (fix_rng rt, rel) iv (fix_rng scr) (Array.map fix_rng bl))
  | Constr.Unsafe.Fix idx i tl bl => Constr.Unsafe.make (Constr.Unsafe.Fix idx i (Array.map (fun b => Binder.unsafe_make (Binder.name b) (Binder.relevance b) (fix_rng (Binder.type b))) tl) (Array.map fix_rng bl))
  | Constr.Unsafe.CoFix i tl bl => Constr.Unsafe.make (Constr.Unsafe.CoFix i (Array.map (fun b => Binder.unsafe_make (Binder.name b) (Binder.relevance b) (fix_rng (Binder.type b))) tl) (Array.map fix_rng bl))
  | _ => c
  end.


Ltac2 run_rw_rng (pairs : (constr * constr) list) (tab : string) (secs : string list) (s : string) : unit :=
  KReplay.kr_revert ();
  let ph := { contents := [] } in
  let c := KReplay.decode_ph (Some ph) tab (KReplay.kr_secs secs) s in
  let c := fix_rng (KRzUD.zrep_with pairs c) in
  Std.exact_no_check c;
  List.iter (fun (e, b) => Control.new_goal e; Control.enter (fun () => Std.exact_no_check (fix_rng (KRzUD.zrep_with pairs b)))) (ph.(contents)).
